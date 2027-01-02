"use strict";

function normalize(text) {
  return text.normalize("NFKD").replace(/\p{M}/gu, "").toLowerCase()
    .replace(/['’]s\b/g, "").replace(/['’]/g, "").replace(/\ba\*/g, "astar")
    .replace(/[^\p{L}\p{N}]+/gu, " ").trim().replace(/\ba star\b/g, "astar");
}

const compact = text => text.replaceAll(" ", "");
const words = text => " " + text + " ";
const bound = text => text.normalize("NFKD").toLowerCase().replace(/theta/g, "θ").replace(/omega/g, "ω")
  .replace(/[\s^·⋅*]/g, "").replaceAll("−", "-");
const plain = html => html.replace(/<[^>]*>/g, " ");

function indexRecord(row) {
  const name = normalize(row.title);
  const aliases = (row.aliases || "").split(",").map(normalize).filter(Boolean);
  const labels = [name, ...aliases];
  const definitions = [...row.proofs, ...(row.related || []), ...(row.alternative || [])];
  const symbols = [row.code, row.checker?.[0], ...definitions.map(([name]) => name)].filter(Boolean);
  const keys = normalize(symbols.join(" "));
  const about = normalize([row.area, row.topic, row.case?.headline, row.insight, plain(row.scope)].join(" "));
  const body = normalize([row.work, row.storage, row.pseudocode, row.case?.text, plain(row.unit || "")].join(" "));
  return {
    name, aliases, labels, compact: labels.map(compact),
    symbols: words(keys), about: words(about), titles: words(labels.join(" ")),
    full: words([labels.join(" "), keys, about, body].join(" ")),
    time: bound(row.time), space: bound(row.space)
  };
}

// Prefer a named algorithm to a passing mention in another procedure.
function matches(term) {
  const formula = term.trim().match(/^(?:(time|space)\s*:\s*)?((?:[oOΘΩ]|theta|omega)\s*\(.+\))$/i);
  if (formula) {
    const target = formula[1]?.toLowerCase();
    const expr = bound(formula[2]);
    return index => {
      if (target !== "space" && index.time.includes(expr)) return 0;
      if (target !== "time" && index.space.includes(expr)) return 1;
      return Infinity;
    };
  }
  const value = normalize(term).replace(/^algorithmanalysis /, "").replace(/ algorithm$/, "");
  if (!value) return () => 0;
  const joined = compact(value);
  const phrase = words(value);
  const tokens = value.split(" ");
  const every = text => tokens.every(t => text.includes(t.length < 4 ? words(t) : " " + t));
  return index => {
    if (index.name === value || index.compact[0] === joined) return 0;
    if (index.name.startsWith(value + " ") || (index.aliases.includes(value) && words(index.name).includes(phrase))) return 1;
    if (index.aliases.includes(value)) return 2;
    if (words(index.name).includes(phrase)) return 3;
    if (index.titles.includes(phrase) || index.compact.includes(joined)) return 4;
    if (index.symbols.includes(phrase)) return 5;
    if (index.name.startsWith(value) || index.labels.some(k => k.includes(" " + value))) return 6;
    if (joined.length > 3 && index.compact.some(k => k.includes(joined))) return 7;
    if (every(index.titles)) return 8;
    if (index.about.includes(phrase)) return 9;
    if (value.length > 3 && index.symbols.includes(value)) return 10;
    if (value.length > 2 && every(index.full)) return 11;
    return Infinity;
  };
}

function findRows(folder, text) {
  const rank = matches(text);
  const hits = [];
  for (const row of records) {
    if (folder !== "all" && folder !== row.folder && folder !== row.topicId &&
        !(folder === "cases" && row.case) && !(folder === "saved" && saved.has(row.slug))) continue;
    const score = rank(row.index);
    if (Number.isFinite(score)) hits.push({row, score});
  }
  if (text) {
    hits.sort((a, b) => a.score - b.score);
    // Short acronyms such as LIS should not collect every prefix of "list".
    if (normalize(text).length <= 3 && hits.some(hit => hit.score <= 4)) {
      return hits.filter(hit => hit.score <= 5).map(hit => hit.row);
    }
  }
  return hits.map(hit => hit.row);
}

function closeSpelling(text) {
  const word = normalize(text);
  if (word.length < 4 || word.length > 40 || word.includes(" ")) return null;
  for (const row of records) {
    for (const label of row.index.labels) {
      for (const token of label.split(" ")) {
        if (token === word || Math.abs(word.length - token.length) > 1) continue;
        let i = 0;
        while (token[i] === word[i]) i++;
        const a = word.slice(i), b = token.slice(i);
        if (a.slice(1) === b || a === b.slice(1) || a.slice(1) === b.slice(1) ||
            (a.length > 1 && a[0] === b[1] && a[1] === b[0] && a.slice(2) === b.slice(2))) {
          return token;
        }
      }
    }
  }
  return null;
}
