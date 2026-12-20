//! Error-path evidence for the optional CLI exit policy. This never supplies
//! a proof judgment or changes the decoder's selected input error.
use super::{Cause, ObjectOnly};
use serde::Deserialize;
use serde_json::value::RawValue;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Expression {
    #[serde(rename = "ie")]
    _index: u32,
    #[serde(rename = "strVal")]
    value: Text,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Name {
    #[serde(rename = "in")]
    _index: u32,
    #[serde(rename = "str")]
    component: ObjectOnly<Component>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Component {
    #[serde(rename = "pre")]
    _prefix: u32,
    #[serde(rename = "str")]
    value: Text,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Bytes<'a> {
    #[serde(rename = "ie")]
    _index: u32,
    #[serde(borrow, rename = "byteArrayVal")]
    value: &'a RawValue,
}

struct Text {
    invalid: bool,
}
impl<'de> Deserialize<'de> for Text {
    fn deserialize<D: serde::Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        struct Visitor;
        impl serde::de::Visitor<'_> for Visitor {
            type Value = Text;
            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a JSON string")
            }
            fn visit_bytes<E>(self, bytes: &[u8]) -> Result<Text, E> {
                // serde_json decodes paired escapes to UTF-8, preserves raw
                // octets and encodes unpaired surrogates as invalid UTF-8.
                Ok(Text {
                    invalid: std::str::from_utf8(bytes).is_err(),
                })
            }
        }
        decoder.deserialize_bytes(Visitor)
    }
}

pub(super) fn confirmed(input: &[u8], cause: Cause) -> bool {
    // Serde also accepts positional structs. Only object records count.
    if input.len() > 4096 || input.trim_ascii_start().first() != Some(&b'{') {
        return false;
    }
    match cause {
        Cause::Framing => {
            // Byte deserialization permits unescaped controls. Require a
            // complete JSON value independently before inspecting the bytes.
            if serde_json::from_slice::<serde::de::IgnoredAny>(input).is_err() {
                return false;
            }
            serde_json::from_slice::<Expression>(input).is_ok_and(|row| row.value.invalid)
                || serde_json::from_slice::<Name>(input)
                    .is_ok_and(|row| row.component.value.invalid)
        }
        Cause::InvalidRecord => {
            let Ok(row) = serde_json::from_slice::<Bytes<'_>>(input) else {
                return false;
            };
            let raw = row.value.get();
            !raw.starts_with('"')
                || serde_json::from_str::<String>(raw).is_ok_and(|text| {
                    !text.len().is_multiple_of(2)
                        || text
                            .bytes()
                            .any(|c| !matches!(c, b'0'..=b'9' | b'a'..=b'f'))
                })
        }
        _ => false,
    }
}
