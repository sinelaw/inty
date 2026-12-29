// inty: reject
// A function's own `name` is read-only.
const f = Object.assign((x) => x + 1, {name: "abc"}); console.log(f(1));
