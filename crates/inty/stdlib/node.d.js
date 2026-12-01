// inty stdlib: Node's globals, for a script run by Node that uses them
// without importing (`--lib builtin:node`): `process`, as `node:process`
// gives it (an `env` entry is `String | Undefined`).

/** type NodeWritable = {write: (String) => Boolean} */

/** const process: {argv: String[], env: Dict<String>, exit: (Number) => Undefined, stdout: NodeWritable, stderr: NodeWritable} */
const process;
