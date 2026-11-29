// inty: reject
// A polymorphic annotation's optional field may be left out by a caller,
// so the body can't read it as if it were there: `pick({})` makes
// `o.tag.length` throw. (main accepted it: the read decided the field
// was there, for the scheme its callers had already been given.)
/** function pick<a>(o: {tag?: String}, x: a) => a */
function pick(o, x) { o.tag.length; return x; }
pick({}, 1).toFixed(0);
