// inty: reject
// Each use of a type alias has its own optional fields: reading `tag` off
// the value of `Opt` built without it is still rejected, whatever another
// value of `Opt` has.
/** type Opt = {name: String, tag?: String} */
/** const without: Opt */
const without = { name: "a" };
/** const withTag: Opt */
const withTag = { name: "b", tag: "t" };
withTag.tag.length.toFixed(0);
without.tag.length.toFixed(0);
