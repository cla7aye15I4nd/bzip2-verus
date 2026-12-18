//! Decoder probes consume a control byte, a four-byte seed and the stream.
//! CLI and FILE* calls need the stream itself, including malformed streams.
pub const RAW: &str = "tests/corpus/c";
pub const DECODER: &str = "tests/corpus/d";

pub fn payload(bytes: &[u8]) -> Option<&[u8]> {
    bytes.get(5..)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn split_control_header() {
        assert_eq!(payload(b"1234"), None);
        assert_eq!(payload(b"12345"), Some(&b""[..]));
        assert_eq!(payload(b"12345BZh9"), Some(&b"BZh9"[..]));
    }
}
