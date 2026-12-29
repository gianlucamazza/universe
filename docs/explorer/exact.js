// Inputs are Gaussian integers in [-9,9]^8 divided by a common denominator.
// All decisions and the witness use small integers. Floats only guide the plots.
function solve(v, scale = 1) {
  if (
    v.length !== 8 ||
    v.some((x) => !Number.isInteger(x) || Math.abs(x) > 9) ||
    !Number.isInteger(scale) ||
    scale < 1 ||
    scale > 99
  )
    throw Error("Interi da −9 a 9 e denominatore da 1 a 99.");
  const add = ([a, b], [c, d]) => [a + c, b + d],
    mul = ([a, b], [c, d]) => [a * c - b * d, a * d + b * c],
    conj = ([a, b]) => [a, -b],
    times = (k, [a, b]) => [k * a, k * b];
  const [a, b, c, d] = [0, 2, 4, 6].map((i) => v.slice(i, i + 2));
  const det = add(mul(a, d), times(-1, mul(b, c)));
  const norm = ([x, y]) => x * x + y * y,
    f = v.reduce((s, x) => s + x * x, 0),
    D = norm(det);
  const root = Math.floor(Math.sqrt(D)),
    rational = root * root === D;
  const t = f + 2 * root,
    s = scale ** 2;
  const result = {
    f,
    D,
    s,
    limit: (f + 2 * Math.sqrt(D)) / s,
    kind: rational ? "obstruction" : "irrational",
    t: rational ? t : null,
  };
  if (!rational) return result;
  for (let x = 0; x * x <= t; x++) {
    const y = Math.floor(Math.sqrt(t - x * x));
    if (x * x + y * y !== t) continue;
    const z = [x, y],
      h = [a, c, b, d].map((u) => mul(z, conj(u)));
    const adj = ([p, q, r, u]) => [u, times(-1, q), times(-1, r), p];
    // Invertible case: z(C* + |det C| C^-1)/t. At rank one,
    // complete the partial isometry K=zC*/t with adj(K*).
    const other = root
      ? adj([a, b, c, d]).map((u) => mul(mul(z, conj(det)), u))
      : adj([h[0], h[2], h[1], h[3]].map(conj));
    result.matrix = t
      ? h.map((u, i) => add(times(root || 1, u), other[i]))
      : [
          [1, 0],
          [0, 0],
          [0, 0],
          [1, 0],
        ];
    result.den = t * (root || 1) || 1;
    Object.assign(result, { kind: "exact", x, y });
    break;
  }
  return result;
}

// SU(2) is the unit sphere in R^4. A phase does not affect the score.
// Project the dominant right singular direction onto rational sphere points.
function approach([a, A, b, B, c, C, d, D], scale) {
  const u = [a + d, D - A, c - b, -C - B],
    v = [A + D, a - d, C - B, c + b];
  const dot = (x, y) => x.reduce((s, e, i) => s + e * y[i], 0);
  const angle = Math.atan2(2 * dot(u, v), dot(u, u) - dot(v, v)) / 2;
  const e = u.map((x, i) => x * Math.cos(angle) + v[i] * Math.sin(angle));
  const length = Math.hypot(...e);
  if (!length) return [];
  const p = e
    .slice(1)
    .map((x) => (x * (e[0] < 0 ? -1 : 1)) / (length + Math.abs(e[0])));
  let best = -1,
    point;
  return Array.from({ length: 11 }, (_, i) => {
    const k = 2 ** i,
      m = p.map((x) => Math.round(x * k)),
      r = dot(m, m);
    const q = [k * k - r, ...m.map((x) => 2 * k * x)],
      den = k * k + r;
    const val = (dot(q, u) ** 2 + dot(q, v) ** 2) / (den * scale) ** 2;
    if (val > best) {
      best = val;
      point = { q, den, val };
    }
    return point;
  });
}
if (typeof module !== "undefined") module.exports = { solve, approach };
