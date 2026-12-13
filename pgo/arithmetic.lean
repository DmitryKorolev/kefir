/-
Wide natural-number arithmetic workload: profile-guided build training
input, weighted 1 against Init.Prelude's 10 (see pgo/inputs.sha256).

Exercises the kernel's accelerated Nat operations on values far wider than
64 bits (mul, div, mod, gcd, pow, land, lor, xor, shifts, log2) inside
ordinary structural recursion, so profile-guided builds see these paths as
hot. It is training input only, not a test of any arena case.
-/

set_option maxRecDepth 100000

/-- Carry-less (GF(2)[x]) product by shift-and-xor, one bit of `b` per step. -/
def clmul : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b => cond (b &&& 1 == 1) a 0 ^^^ clmul k (a <<< 1) (b >>> 1)

/-- Square-and-multiply modular power with an explicit bit budget. -/
def powMod : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | k + 1, b, e, m =>
    let r := powMod k (b * b % m) (e >>> 1) m
    cond (e &&& 1 == 1) (r * b % m) r

/-- Consecutive Fibonacci numbers by repeated wide addition. -/
def fibPair : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 => let p := fibPair n; (p.2, p.1 + p.2)

def fib (n : Nat) : Nat := (fibPair n).1

/-- Population count of a wide value, one shift per bit. -/
def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => (x &&& 1) + popcount k (x >>> 1)

/-- Two wide operands with irregular bit patterns. -/
def wideA : Nat := 3 ^ 700 + 2 ^ 1000 + 12345678901234567890
def wideB : Nat := 7 ^ 400 * 11 ^ 120 + 2 ^ 777 - 1

theorem clmul_comm : (clmul 1200 wideA (wideB % 2 ^ 1100) ==
    clmul 1200 (wideB % 2 ^ 1100) wideA) = true := rfl

theorem fermat_m607 : (powMod 610 3 (2 ^ 607 - 2) (2 ^ 607 - 1) == 1) = true := rfl

theorem fermat_m521 : (powMod 530 5 (2 ^ 521 - 2) (2 ^ 521 - 1) == 1) = true := rfl

theorem fib_gcd : (Nat.gcd (fib 1500) (fib 1000) == fib 500) = true := rfl

theorem divmod_roundtrip :
    ((wideA * wideB + 987654321) / wideB == wideA &&
      (wideA * wideB + 987654321) % wideB == 987654321) = true := rfl

theorem bitwise_identities :
    ((wideA ||| wideB) - (wideA &&& wideB) == wideA ^^^ wideB &&
      (wideA ^^^ wideB) ^^^ wideB == wideA &&
      ((wideA <<< 2048) >>> 2048) == wideA) = true := rfl

theorem popcount_xor :
    (popcount 1400 (wideA ^^^ wideB) + 2 * popcount 1400 (wideA &&& wideB) ==
      popcount 1400 wideA + popcount 1400 wideB) = true := rfl

theorem log2_pow : (Nat.log2 (wideB ^ 3) == Nat.log2 (wideB ^ 3 >>> 900) + 900) = true := rfl
