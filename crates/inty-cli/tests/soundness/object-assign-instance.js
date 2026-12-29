// inty: reject
// An instance's field stored over a target's of another type.
class C { constructor() { this.x = 1; } }
console.log(Object.assign({x: "s"}, new C()).x.toUpperCase());
