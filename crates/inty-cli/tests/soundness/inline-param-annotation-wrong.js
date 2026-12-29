// inty: reject
// The annotation holds the calls to it.
const area = (b /*: { w: Number } */) => b.w;
area({ w: "2" });
