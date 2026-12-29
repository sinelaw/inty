// inty: reject
// A typed array's `map` gives a typed array: its function gives numbers.
const a = new Float32Array(2).map(x => x + "!");
