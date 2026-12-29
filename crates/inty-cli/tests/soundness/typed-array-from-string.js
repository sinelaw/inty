// inty: reject
// `Float32Array.from`'s function gives numbers.
Float32Array.from([1, 2], x => `${x}`);
