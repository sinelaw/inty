// inty: reject
// Each instance of a row-polymorphic function still requires its field.
const getX = (o) => o.x;
getX({ x: 1 }).toFixed(0);
getX({ y: 1 }).toFixed(0);
