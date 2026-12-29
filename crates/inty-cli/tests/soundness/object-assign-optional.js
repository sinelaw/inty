// inty: accept
// An optional field of the source is optional in the result.
/** const f: (s: {name: String, age?: Number}) => Number | Undefined */
const f = (s) => Object.assign({}, s).age; console.log(f({name: "a"}));
