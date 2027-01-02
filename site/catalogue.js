"use strict";

const $ = id => document.getElementById(id);
const records = JSON.parse($("records").textContent);
const repo = "https://github.com/vltanh/lean4-algorithm-analysis/blob/main/";
const topics = [...new Set(records.map(row => row.area))];
const icons = {
  "Graph algorithms": "graph", "Search and ordering": "sort", "Sequences and strings": "sequence",
  "Data structures": "stack", "Optimization and constraint solving": "opt",
  "Arithmetic and transforms": "math", "Geometry and spatial search": "geometry",
  "Streaming and online algorithms": "stream", "Reusable analysis": "reuse"
};
const folders = new Map([
  ["all", ["All algorithms", "grid"]], ["cases", ["Counterexamples", "case"]],
  ["saved", ["Saved", "mark"]], ...topics.map(area => [area.toLowerCase().replaceAll(" ", "-"), [area, icons[area] || "book"]])
]);
const content = $("content");
const query = $("query");
const icon = name => `<svg class="icon" aria-hidden="true"><use href="#i-${name}"/></svg>`;
const safe = text => String(text).replaceAll("&", "&amp;").replaceAll("<", "&lt;")
  .replaceAll(">", "&gt;").replaceAll('"', "&quot;");
const link = (href, label) => `<a href="${safe(href)}">${safe(label)}${icon("out")}</a>`;
function retrieve(key, fallback) {
  try { return JSON.parse(localStorage.getItem("catalogue." + key)) ?? fallback; }
  catch { return fallback; }
}

function store(key, value) {
  try { localStorage.setItem("catalogue." + key, JSON.stringify(value)); }
  catch { $("notice").textContent = "Storage is unavailable. Changes will last until you reload."; }
}

function setTheme(theme) {
  document.documentElement.dataset.theme = theme;
  const dark = theme === "dark";
  $("theme").innerHTML = icon(dark ? "sun" : "moon");
  $("theme").title = dark ? "Use light theme" : "Use dark theme";
  $("theme").setAttribute("aria-label", $("theme").title);
}

const bookmarkList = retrieve("saved", []);
const saved = new Set(Array.isArray(bookmarkList) ? bookmarkList : []);
setTheme(retrieve("theme", matchMedia("(prefers-color-scheme: dark)").matches ? "dark" : "light"));
$("theme").onclick = () => {
  const next = document.documentElement.dataset.theme === "dark" ? "light" : "dark";
  setTheme(next);
  store("theme", next);
};

const articles = new Map();
const sections = new Map();
for (const row of records) {
  row.index = indexRecord(row);
  row.folder = [...folders].find(([, [name]]) => name === row.area)[0];
  articles.set(row.slug, row);
  sections.set(row.topicId, row);
}
const sectionOptions = topics.map(area => {
  const options = [...sections.values()].filter(r => r.area === area)
    .map(r => `<option value="${r.topicId}">${safe(r.topic)}</option>`).join("");
  return `<optgroup label="${safe(area)}">${options}</optgroup>`;
}).join("");

const searchHash = (folder, text) => "#" + folder + (text ? "?q=" + encodeURIComponent(text) : "");
const articleHash = (row, example = false) => "#read/" + row.slug + (example ? "/example" : "");
const labelFor = key => sections.get(key)?.topic || folders.get(key)?.[0] || "All algorithms";
const isArticle = () => location.hash.startsWith("#read/");
let folder = "all";
let previousList = "#all";
let selected = null;
let displayed = [];
let visibleHash;
const positions = new Map();
const focusedResult = new Map();

function sidebar(active) {
  const currentSubject = sections.get(active)?.folder || active;
  $("topics").innerHTML = [...folders].map(([key, [label, glyph]], i) => {
    const current = currentSubject === key ? ' aria-current="page"' : "";
    const heading = i === 3 ? `<label class="jump">${icon("index")}Topic index${icon("down")}
      <select id="jump" aria-label="Jump to a topic"><option value="">Jump to a topic</option>
      ${sectionOptions}</select></label><h2>Subjects</h2>` : "";
    const href = searchHash(key, selected ? "" : query.value);
    return `${heading}<a href="${safe(href)}"${current}>${icon(glyph)}<span>${safe(label)}</span></a>`;
  }).join("");
  $("jump").onchange = event => {
    const key = event.target.value;
    if (key) location.hash = searchHash(key, "");
    toggleMenu(false);
    event.target.value = "";
  };
  $("browse").innerHTML = icon("grid") + "<span>" + safe(folders.get(currentSubject)?.[0] || "Browse topics") + "</span>" + icon("down");
}

function toggleMenu(open) {
  $("browse").setAttribute("aria-expanded", String(open));
  $("topics").classList.toggle("expanded", open);
  if (open) $("topics").scrollTop = 0;
}
$("browse").onclick = () => toggleMenu(!$("topics").classList.contains("expanded"));
function dismissMenu(event) {
  if ($("topics").classList.contains("expanded") && !event.target.closest("aside")) toggleMenu(false);
}
document.addEventListener("pointerdown", dismissMenu);
document.addEventListener("focusin", dismissMenu);

function bookmark(row, wide = false) {
  const on = saved.has(row.slug);
  const label = on ? "Remove from saved" : "Save algorithm";
  return `<button type="button" class="bookmark${wide ? " wide" : ""}" data-save="${row.slug}"
    aria-pressed="${on}" title="${label}" aria-label="${label}, ${safe(row.title)}">
    ${icon("mark")}${wide ? (on ? "Saved" : "Save") : ""}</button>`;
}

function result(row, showTopic) {
  const secondary = folder === "cases" ? row.case.headline : showTopic ? row.topic : "";
  return `<li class="row"><a class="open" href="${articleHash(row, folder === "cases")}">
    <span class="entry-name">${safe(row.title)}${secondary ? "<small>" + safe(secondary) + "</small>" : ""}</span>
    <span class="estimate"><small>Time</small>${safe(row.time)}</span>
    <span class="estimate"><small>Space</small>${safe(row.space)}</span>
    ${icon("right")}</a>${bookmark(row)}</li>`;
}

function showList() {
  selected = null;
  const text = query.value.trim();
  displayed = findRows(folder, text);
  const topic = sections.get(folder);
  const title = text ? "Search results" : folder === "all" ? "Algorithm catalogue" : labelFor(folder);
  const caption = text ? (folder === "all" ? "All subjects" : labelFor(folder)) :
    folder === "cases" ? "Inputs that expose a hidden assumption or separate two guarantees." :
    folder === "saved" ? "Your bookmarks in this browser." :
    "Compare time and space, then open a procedure for pseudocode and proofs.";
  document.title = title + " · Algorithm Analysis";
  const context = topic && !text ? `<a class="back" href="#${topic.folder}">${icon("left")}${safe(topic.area)}</a>` : "";
  let html = `<div class="intro">${context}<h1>${safe(title)}</h1><p>${safe(caption)}</p></div>`;
  const grouped = !text && !topic && folder !== "cases" && folder !== "saved";
  const groups = new Map();
  for (const row of displayed) {
    const group = grouped ? row.topic : "Algorithm";
    if (!groups.has(group)) groups.set(group, []);
    groups.get(group).push(row);
  }
  if (!displayed.length) {
    const suggestion = folder === "all" && closeSpelling(text);
    const savedEmpty = folder === "saved" && !text;
    html += `<div class="empty">${icon(savedEmpty ? "mark" : "search")}
      <h2>${savedEmpty ? "No saved algorithms yet" : "No matching algorithms"}</h2>
      ${suggestion ? `<p>Did you mean <a href="${searchHash("all", suggestion)}">${safe(suggestion)}</a>?</p>` : ""}
      <p>${savedEmpty ? "Use the bookmark next to an algorithm to save it here." :
        "Try a shorter name, a different spelling or a broader subject."}</p>
      <a href="${folder !== "all" && text ? searchHash("all", text) : "#all"}">
      ${folder !== "all" && text ? "Search all subjects" : "Browse all algorithms"}</a></div>`;
  }
  for (const [heading, rows] of groups) {
    html += `<section class="group"><div class="columns">
      <h2>${safe(heading)}</h2><span>Time</span><span>Space</span></div>
      <ul>${rows.map(r => result(r, !grouped && !topic)).join("")}</ul></section>`;
  }
  content.innerHTML = html;
  $("notice").textContent = displayed.length ? "First result, " + displayed[0].title : "No results";
  sidebar(folder);
}

function codeBlock(row) {
  const keyword = /\b(if|then|else|for|each|from|in|to|while|do|repeat|until|return|continue|break|and|or|not|true|false|none|yield|when|with|where|function)\b|←/g;
  return `<section class="procedure"><div class="toolbar"><h2>Pseudocode</h2>
    <button type="button" id="copy">${icon("copy")}Copy</button></div>
    <pre><code>${row.pseudocode.trimEnd().split("\n").map(line => {
      const indent = line.length - line.trimStart().length;
      return `<span class="line" style="--hang:${indent + 2}ch">${safe(line).replace(keyword, '<b>$&</b>')}</span>`;
    }).join("\n")}</code></pre></section>`;
}

function analysis(row) {
  return `<section class="analysis"><h2>Runtime and space</h2>
    <dl><dt>Time</dt><dd><strong>${safe(row.time)}</strong> ${safe(row.work)}</dd>
    <dt>Space</dt><dd><strong>${safe(row.space)}</strong> ${safe(row.storage)}</dd></dl></section>`;
}

function finding(row) {
  if (!row.case) return `<section><h2>Key detail</h2><p>${safe(row.insight)}</p></section>`;
  const sources = Object.entries(row.case.sources || {});
  return `<section class="finding" tabindex="-1">
    <a class="example-title" href="${articleHash(row)}">${icon("up")}${safe(row.title)}</a>
    <h2>${safe(row.case.headline)}</h2>
    ${row.case.figure ? '<figure id="example"></figure>' : ""}
    ${row.case.text.trim().split("\n").map(p => "<p>" + safe(p) + "</p>").join("")}
    ${sources.length ? '<div class="links">' + sources.map(([name, url]) => link(url, name)).join("") + "</div>" : ""}</section>`;
}

function evidence(row) {
  const claims = row.bound ? `<div class="claim"><strong>${row.kind}</strong><div>${row.bound}</div></div>
    <p>${row.unit}</p>` : row.checker ?
    "<p>The checker establishes correctness for the accepted result or its fallback. The cost estimates above concern the pseudocode.</p>" :
    "<p>The linked statement establishes correctness. The runtime and space estimates above describe the pseudocode.</p>";
  const primary = [link(repo + row.file, row.code)];
  if (row.checker) primary.push(link(repo + row.checker[1], "Checker · " + row.checker[0]));
  if (row.upstream) primary.push(link(row.upstream, "Graph proof"));
  if (row.example) primary.push(link(repo + "examples/" + row.example + ".lean", "Worked example"));
  const references = (label, entries) => entries?.length
    ? `<details><summary>${label}</summary><div class="links proofs">${entries.map(([name, path]) => link(repo + path, name)).join("")}</div></details>`
    : "";
  const further = row.readings.map(([name, url]) => link(url, name));
  return `<section class="evidence"><h2>Lean result</h2>${claims}
    <div class="links">${primary.join("")}</div>
    ${references("Proofs", row.proofs)}
    ${references("Related definitions", row.related)}
    ${references("Checked variant", row.alternative)}
    ${further.length ? '<details><summary>Readings and exercises</summary><div class="links">' + further.join("") + "</div></details>" : ""}
    </section>`;
}

function returnLink() {
  const label = previousList.includes("?q=") ? "Search results" : labelFor(folder);
  return `<a class="back" href="${safe(previousList)}">${icon("left")}${safe(label)}</a>`;
}

function showArticle(row) {
  selected = row;
  document.title = row.title + " · Algorithm Analysis";
  sidebar(row.folder);
  const siblings = records.filter(other => other.topic === row.topic && other !== row);
  content.innerHTML = `<article>
    <div class="tools">${returnLink()}${bookmark(row, true)}</div>
    <h1>${safe(row.title)}</h1><p class="scope">${row.scope}</p>
    ${row.case ? `<a class="jump-example" href="${articleHash(row, true)}">${icon("case")}See worked example${icon("down")}</a>` : ""}
    ${codeBlock(row)}${analysis(row)}${finding(row)}${evidence(row)}
    <section class="related"><h2><a href="#${row.topicId}">${safe(row.topic)}</a></h2>
      ${siblings.map(other => `<a href="${articleHash(other)}">${safe(other.title)}${icon("right")}</a>`).join("")}
      <a href="#${row.folder}">Browse ${safe(row.area.toLowerCase())}${icon("right")}</a>
    </section>
  </article>`;
  if (row.case?.figure) drawExample($("example"), illustrations[row.case.figure]());
  $("copy").onclick = copyCode;
}

async function copyCode() {
  const button = $("copy");
  try {
    await navigator.clipboard.writeText(selected.pseudocode.trimEnd());
    button.textContent = "Copied";
    $("notice").textContent = "Pseudocode copied";
  } catch {
    const range = document.createRange();
    range.selectNodeContents(content.querySelector("code"));
    getSelection().removeAllRanges();
    getSelection().addRange(range);
    button.textContent = "Selected";
    $("notice").textContent = "Pseudocode selected. Use the copy command.";
  }
  setTimeout(() => { button.innerHTML = icon("copy") + "Copy"; }, 1700);
}

function clearButton() {
  $("clear").hidden = !query.value;
  $("search").querySelector("kbd").hidden = !!query.value;
}

function route(first = false) {
  const [path, params] = location.hash.slice(1).split("?");
  const [, slug, section] = path.split("/");
  const article = isArticle() && articles.get(slug);
  const example = article?.case && section === "example";
  visibleHash = location.hash || "#all";
  const position = positions.get(visibleHash);
  query.value = "";
  toggleMenu(false);
  if (article || path === "guide") {
    previousList = history.state?.list || (first && example ? "#cases" : previousList);
    folder = previousList.slice(1).split("?")[0];
    history.replaceState({list: previousList}, "");
    if (article) {
      if (selected !== article) showArticle(article);
    } else {
      selected = null;
      document.title = "Reading guide · Algorithm Analysis";
      sidebar(null);
      content.innerHTML = returnLink() + $("manual").innerHTML;
    }
  } else {
    folder = folders.has(path) || sections.has(path) ? path : "all";
    query.value = new URLSearchParams(params).get("q") || "";
    previousList = searchHash(folder, query.value);
    showList();
  }
  clearButton();
  const key = focusedResult.get(visibleHash);
  const focus = key && content.querySelector(`[data-save="${key}"]`)?.previousElementSibling;
  if (!first) (focus || content).focus({preventScroll: true});
  if (example && position == null) {
    const finding = content.querySelector(".finding");
    finding.focus({preventScroll: true});
    finding.scrollIntoView();
  } else {
    window.scrollTo(0, position || 0);
  }
}

function search() {
  const fromDetail = isArticle() || location.hash === "#guide";
  if (fromDetail) folder = "all";
  const hash = searchHash(folder, query.value);
  history[fromDetail ? "pushState" : "replaceState"](null, "", hash);
  previousList = visibleHash = hash;
  positions.delete(hash);
  focusedResult.delete(hash);
  clearButton();
  toggleMenu(false);
  showList();
  window.scrollTo(0, 0);
}

query.oninput = search;
$("clear").onclick = () => { query.value = ""; search(); query.focus(); };
$("search").onsubmit = event => {
  event.preventDefault();
  if (isArticle() || location.hash === "#guide") search();
  if (displayed.length) content.querySelector(".open").click();
};
$("skip").onclick = event => { event.preventDefault(); content.focus(); };
window.addEventListener("scroll", () => positions.set(visibleHash, window.scrollY), {passive: true});
document.addEventListener("click", event => {
  const anchor = event.target.closest("a");
  if (anchor && anchor.getAttribute("href")?.startsWith("#") && anchor.id !== "skip" &&
      !event.ctrlKey && !event.metaKey && !event.shiftKey) {
    if (anchor.classList.contains("open")) {
      focusedResult.set(visibleHash, anchor.nextElementSibling.dataset.save);
      positions.set(visibleHash, window.scrollY);
    }
    if (!anchor.classList.contains("back")) {
      positions.delete(anchor.hash);
      focusedResult.delete(anchor.hash);
    }
    if (anchor.hash === location.hash) {
      toggleMenu(false);
      window.scrollTo(0, 0);
    }
  }
  const button = event.target.closest("[data-save]");
  if (!button) return;
  const key = button.dataset.save;
  const row = articles.get(key);
  if (saved.has(key)) saved.delete(key);
  else saved.add(key);
  store("saved", [...saved]);
  if (!selected && folder === "saved") {
    const index = displayed.indexOf(row);
    showList();
    const buttons = content.querySelectorAll(".bookmark");
    (buttons[index] || buttons[index - 1] || content).focus({preventScroll: true});
  } else {
    const parent = button.parentNode;
    button.outerHTML = bookmark(row, Boolean(selected));
    parent.querySelector(".bookmark").focus({preventScroll: true});
  }
  $("notice").textContent = (saved.has(key) ? "Saved " : "Removed ") + row.title;
});
document.addEventListener("keydown", event => {
  if (event.altKey || event.ctrlKey || event.metaKey) return;
  if (event.key === "/" && event.target !== query) {
    event.preventDefault();
    query.focus();
    query.select();
  } else if (event.key === "Escape") {
    if ($("topics").classList.contains("expanded")) {
      toggleMenu(false);
      $("browse").focus();
    } else if (query.value) $("clear").click();
    else if (event.target === query) query.blur();
  } else if (event.key === "ArrowDown" || event.key === "ArrowUp") {
    if (event.target !== query && !event.target.matches(".open")) return;
    const links = [...content.querySelectorAll(".open")];
    const index = links.indexOf(event.target) + (event.key === "ArrowDown" ? 1 : -1);
    const next = index === -1 ? query : links[index];
    if (next) { event.preventDefault(); next.focus(); }
  }
});
history.scrollRestoration = "manual";
window.addEventListener("hashchange", () => route());
route(true);
