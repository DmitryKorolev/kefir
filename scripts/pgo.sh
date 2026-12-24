#!/bin/sh
# Profile-guided release build for kefir's Arena entry.
#
#   nix develop -c sh scripts/pgo.sh        # Arena: compiler from flake.nix
#   sh scripts/pgo.sh                       # rustup: needs the llvm-tools component
#
# Trains on the committed exports listed in pgo/inputs.sha256 (Init.Prelude
# and wide arithmetic, weighted 10:1 in each mode),
# then rebuilds target/release/kefir with the merged profile. Code that
# training never runs is compiled as cold; kernels that must stay fast
# regardless are written so their speed does not depend on the profile.
# KEFIR_PGO_FLAGS replaces the default RUSTFLAGS. Any failure aborts
# the build without falling back to an untrained binary.
set -eu
cd "$(dirname "$0")/.."

# Use the same release profile for training and profile use.
export CARGO_PROFILE_RELEASE_OPT_LEVEL=3
export CARGO_PROFILE_RELEASE_LTO=fat
flags=${KEFIR_PGO_FLAGS:--C target-cpu=native}
# Follow Alexey Ivanov's arena-minute PGO driver (42ba83e45).
# Concurrent invocations must never delete or merge one another's raw data.
out=${CARGO_TARGET_DIR:-target}/pgo
mkdir -p "$out"
out=$(cd "$out" && pwd -P)
work=$(mktemp -d "$out/.build.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

# Keep KEFIR_PGO_FLAGS space-separated as before. Pass the profile path
# separately so a checkout or target directory containing spaces works.
sep=$(printf '\037')
encoded=
set -f
for arg in $flags; do
  encoded="$encoded$arg$sep"
done
set +f
mkdir -p "$work/build-profiles" "$work/train" "$work/inputs"

host=$(rustc -vV | sed -n 's/^host: //p')
profdata=$(rustc --print sysroot)/lib/rustlib/$host/bin/llvm-profdata
[ -x "$profdata" ] || { echo "pgo: llvm-profdata missing; add the llvm-tools component" >&2; exit 1; }

# Each training export must decompress to its recorded digest and be accepted.
sha() { (sha256sum "$1" 2>/dev/null || shasum -a 256 "$1") | cut -d' ' -f1; }
while read -r digest name _; do
  gzip -dc "pgo/$name.ndjson.gz" > "$work/inputs/$name.ndjson"
  [ "$(sha "$work/inputs/$name.ndjson")" = "$digest" ] || { echo "pgo: $name digest mismatch" >&2; exit 1; }
done < pgo/inputs.sha256

# Build scripts and proc-macros also run instrumented while compiling; their
# profiles land in build-profiles and are never merged.
# Worker threads share counters in the instrumented build only.
CARGO_ENCODED_RUSTFLAGS="${encoded}-Cllvm-args=--instrprof-atomic-counter-update-all${sep}-Cprofile-generate=$work/build-profiles" \
  cargo build --release --locked --bin kefir --target-dir "$work/generate"
while read -r _ name _; do
  LLVM_PROFILE_FILE="$work/train/$name.profraw" \
    IN="$work/inputs/$name.ndjson" "$work/generate/release/kefir" \
    --axiom-policy=allow-all-declared-axioms > "$work/$name.report" \
    || { echo "pgo: training on $name was not accepted" >&2; exit 1; }
done < pgo/inputs.sha256

# An optional third column weights that input's counts in the merge (default 1).
set --
while read -r _ name weight; do
  set -- "$@" "--weighted-input=${weight:-1},$work/train/$name.profraw"
done < pgo/inputs.sha256
while read -r _ name weight; do
  # Add 8 MiB of JSON whitespace to reach native file dispatch. The
  # decoded records stay identical. Only the training copy is padded.
  awk 'NR <= 1024 { printf "%8192s", "" } { print }' "$work/inputs/$name.ndjson" > "$work/team.ndjson"
  [ "$(wc -c < "$work/team.ndjson")" -ge 8388608 ] || exit 1
  LLVM_PROFILE_FILE="$work/train/$name.team.profraw" \
    IN="$work/team.ndjson" "$work/generate/release/kefir" --proof-threads=8 \
    --axiom-policy=allow-all-declared-axioms > "$work/$name.team.report" \
    || { echo "pgo: worker training on $name was not accepted" >&2; exit 1; }
  set -- "$@" "--weighted-input=${weight:-1},$work/train/$name.team.profraw"
done < pgo/inputs.sha256
"$profdata" merge -o "$work/merged.profdata" "$@"
CARGO_ENCODED_RUSTFLAGS="${encoded}-Cprofile-use=$work/merged.profdata" \
  cargo build --release --locked --bin kefir
