// inty: accept
// A generator whose parameter defaults to a function expression: the
// function in the default is not the generator's body (`yield` was taken
// as a name in it). (A call passes every argument: inty takes a default
// as a type, not as making the parameter optional.)
function* g(cb = function () { return 1; }) { yield cb(); }
for (const x of g(() => 2)) x.toFixed(1);
