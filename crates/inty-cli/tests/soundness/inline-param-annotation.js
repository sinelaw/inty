// inty: accept
// A parameter's own annotation, in arrows, functions and methods.
/** type Box = { w: Number, h?: Number } */
const area = (b /*: Box */) => b.w * (b.h ?? 1);
const one = b /*: Box */ => b.w;
function wide(b /*: Box */, by /*: Number */ = 2) { return b.w * by; }
class C { of({ w, h = 1 } /*: Box */) { return w * h; } }
console.log(area({ w: 2 }) + one({ w: 1, h: 2 }) + wide({ w: 1 }) + new C().of({ w: 3 }));
