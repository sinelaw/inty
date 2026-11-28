// inty: reject
// `xs.at(5) ?? null` may be `null`: used as a number, it throws.
/** const xs: Number[] */
const xs = [1, 2];
const v = xs.at(5) ?? null;
v.toFixed(1);
