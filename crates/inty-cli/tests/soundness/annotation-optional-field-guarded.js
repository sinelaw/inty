// inty: accept
// inty: known-failing: a read of an optional field guarded by a test for `undefined` is checked as unguarded, under a polymorphic annotation as under a monomorphic one
// The read is guarded, so either call runs.
/** function tagLen<a>(o: {tag?: String}, x: a) => a */
function tagLen(o, x) { if (o.tag !== undefined) { o.tag.length; } return x; }
tagLen({ tag: "s" }, 1);
tagLen({}, 2);
