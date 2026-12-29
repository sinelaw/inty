// inty: accept
// The place is evaluated before the source is read: 7.
const src = {a: 1}; const o = [0]; const k = () => { src.a = 7; return 0; };
({a: o[k()] = 1} = src); console.log(o[0]);
