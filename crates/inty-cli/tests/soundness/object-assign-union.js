// inty: reject
// Each member of a union is stored.
/** const f: (u: {x: Number} | {x: String}) => String */
const f = (u) => Object.assign({x: "s"}, u).x.toUpperCase(); console.log(f({x: 1}));
