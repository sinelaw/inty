// inty: accept
// Each use of a type alias has its own optional fields: one value of
// `Opt` without `tag` doesn't stop reading `tag` off another that has it.
// (A read of an optional field gives `String | Undefined`.)
/** type Opt = {name: String, tag?: String} */
/** const without: Opt */
const without = { name: "a" };
/** const withTag: Opt */
const withTag = { name: "b", tag: "t" };
(withTag.tag ?? "").length.toFixed(0);
without.name.length.toFixed(0);
