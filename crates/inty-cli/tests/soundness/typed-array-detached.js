// inty: reject
// A typed array's methods read `this`.
const u = new Uint8Array(3); const {indexOf} = u; console.log(indexOf(1));
