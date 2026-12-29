// inty: reject
// Without a default the missing field is undefined.
const f = (o /*: { a?: Number } */) => { const { a } = o; return a.toFixed(1); };
