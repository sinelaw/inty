// inty: accept
// The target's methods read `this`: the result has the target's own type.
const c = {n: 0, up() { this.n += 1; return this.n; }}; const d = Object.assign(c, {name: "c"}); console.log(d.up(), c.up());
