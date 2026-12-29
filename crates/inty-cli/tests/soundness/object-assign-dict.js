// inty: reject
// A Dict may hold a value for any of the target's fields.
/** const d: Dict<Number> */ const d = {x: 1}; console.log(Object.assign({x: "s"}, d).x.toUpperCase());
