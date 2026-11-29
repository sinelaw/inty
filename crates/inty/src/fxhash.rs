//! The hash maps and sets inference uses: keyed by small values (variable
//! and type ids, names), hashed with rustc's Fx hash rather than the
//! standard library's SipHash, which resists flooding by untrusted keys at
//! several times the cost per key (a fifth of all the work of checking a
//! large program, profiled). Nothing hashed here is chosen by an attacker
//! against the checker's own memory: a program can only make it slower,
//! as it already can by being larger.

/// A hash map with the Fx hash.
pub type HashMap<K, V> = std::collections::HashMap<K, V, rustc_hash::FxBuildHasher>;
/// A hash set with the Fx hash.
pub type HashSet<K> = std::collections::HashSet<K, rustc_hash::FxBuildHasher>;
