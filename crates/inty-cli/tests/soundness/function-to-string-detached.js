// inty: reject
// `toString` reads `this`.
const fn = (x) => x; const g = fn.toString; console.log(g().length);
