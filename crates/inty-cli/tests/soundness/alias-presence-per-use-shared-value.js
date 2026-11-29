// inty: reject
// What one value is, all its aliases are: a function taking `Opt` that
// reads `tag` can't be given the value built without it.
/** type Opt = {name: String, tag?: String} */
/** function tagOf(o: Opt) => String */
function tagOf(o) { return o.tag; }
/** const without: Opt */
const without = { name: "a" };
tagOf(without).length.toFixed(0);
