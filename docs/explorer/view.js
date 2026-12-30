const el = (id) => document.getElementById(id);
const examples = [
  [1, 0, 0, 0, 1, 1, 0, 0],
  [1, 1, 0, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 0, 1, 0],
  [1, 0, -1, 1, 1, 1, 1, 0],
  Array(8).fill(0),
];
for (let j = 0; j < 4; j++) {
  const name = "Riga " + (1 + (j >> 1)) + " colonna " + (1 + (j % 2));
  el("matrix").insertAdjacentHTML(
    "beforeend",
    `<div class="cell"><input type="number" min="-9" max="9" aria-label="${name} reale"> + <input type="number" min="-9" max="9" aria-label="${name} immaginaria"> i</div>`,
  );
}
const fields = [...document.querySelectorAll("#matrix input")],
  buttons = [...document.querySelectorAll("nav button")];
const format = ([a, b]) =>
  b === 0 ? String(a) : a + (b < 0 ? "−" : "+") + Math.abs(b) + "i";
const dec = (x) => x.toLocaleString("it", { maximumSignificantDigits: 9 });
function update() {
  const v = fields.map((f) => f.valueAsNumber),
    k = el("scale").valueAsNumber;
  buttons.forEach((b, i) =>
    b.setAttribute(
      "aria-pressed",
      String(k === 1 && v.every((x, j) => x === examples[i][j])),
    ),
  );
  for (const id of ["kind", "why", "witness", "value"]) el(id).textContent = "";
  el("chart").hidden = true;
  let m;
  try {
    m = solve(v, k);
  } catch (e) {
    el("kind").textContent = e.message;
    return;
  }
  const { s, t, D, f, limit, kind } = m;
  const expr = t === null ? f + " + 2√" + D : String(t);
  el("value").textContent = s === 1 ? expr : "(" + expr + ") / " + s;
  el("kind").textContent =
    kind === "exact" ? "Massimo raggiungibile" : "Solo supremo";
  if (kind === "exact") {
    el("why").textContent =
      `Una soluzione esiste. Il limite vale (${m.x}/${k})² + (${m.y}/${k})². Ecco una matrice ottima.`;
    const [a, b, c, d] = m.matrix.map(format);
    el("witness").textContent = `U = [[${a}, ${b}], [${c}, ${d}]] / ${m.den}`;
  } else if (t === null)
    el("why").textContent =
      `√${D} è irrazionale. Ogni mossa ammessa ha punteggio razionale.`;
  else
    el("why").textContent =
      `${t} non è somma di due quadrati razionali. Dividere per ${k}² non elimina l’ostacolo.`;
  if (!limit) return;
  el("chart").hidden = false;
  const seq = approach(v, k),
    i = el("step").valueAsNumber,
    { q, den, val } = seq[i];
  el("bars").replaceChildren(
    ...seq.map((p, j) => {
      const node = document.createElement("span");
      node.style.height = (100 * p.val) / limit + "%";
      if (j === i) node.className = "active";
      return node;
    }),
  );
  el("score").textContent = "Punteggio ≈ " + dec(val);
  el("gap").textContent =
    "Passo " +
    (i + 1) +
    " di 11 · Distanza dal limite ≈ " +
    dec(Math.max(0, limit - val));
  el("move").textContent = "(" + q.join(", ") + ") / " + den;
}
buttons.forEach(
  (b, i) =>
    (b.onclick = () => {
      fields.forEach((f, j) => (f.value = examples[i][j]));
      el("scale").value = 1;
      el("step").value = 3;
      update();
    }),
);
document.addEventListener("input", update);
buttons[0].click();
