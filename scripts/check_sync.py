"""Check public statements, the theorem index, audit coverage and documentation links."""
import argparse
from collections import defaultdict
from functools import cache
import json
import os
from pathlib import Path
import re
import subprocess

import yaml

import catalog

ROOT = Path(__file__).resolve().parents[1]
PACKAGES = {"Palomar": "main", "Palomar/Applications": "supporting_results"}


def require(test, message):
    if not test:
        raise SystemExit(message)


def text(name):
    return (ROOT / name).read_text(encoding="utf-8")


def theorem_index():
    rows = subprocess.check_output(
        ["lake", "env", "lean", "scripts/Index.lean"], cwd=ROOT, text=True
    )
    groups = defaultdict(list)
    locations = {}
    imports, exports = defaultdict(set), defaultdict(set)
    for row in rows.splitlines():
        module, line, name, kind = row.split("\t")
        if kind == "import":
            imports[module].add(name)
            if line == "true":
                exports[module].add(name)
            continue
        if module == "AlgorithmAnalysis" or module.startswith("AlgorithmAnalysis."):
            require(name.startswith("AlgorithmAnalysis."), f"Unscoped declaration {name} in {module}")
        locations[name] = (module, int(line), kind)
        if kind == "theorem":
            groups[module].append((int(line), name))
    check_layers(imports, exports)
    output = [
        "# Theorems by module", "",
        "Use the [analysis guide](analysis.md) for reusable rules and the "
        "[algorithm catalog](algorithms.md) to choose an algorithm. "
        "Each name below links to its declaration or structure field. "
        "Lean supplies the public theorem names and source locations.", "",
    ]
    names = set()
    for module, items in sorted(groups.items()):
        source = "../" + module.replace(".", "/") + ".lean"
        output.extend([f"## [`{module}`]({source})", ""])
        for line, name in sorted(items):
            names.add(name)
            output.append(f"* [`{name}`]({source}#L{line})")
        output.append("")
    return "\n".join(output), names, locations


def paper_text(stem):
    """Read the same input tree as pdfLaTeX run in docs/paper."""
    def expand(match):
        return paper_text(match[1].removesuffix(".tex"))

    source = text(f"docs/paper/{stem}.tex")
    return re.sub(r"\\(?:input|include)\{([^}]+)\}", expand, source)


def check_alignment(names, folder, paper):
    config = json.loads(text(f"{folder}/comparator.json"))
    metadata = yaml.safe_load(text(f"{folder}/formalization.yaml"))
    entries = metadata["alignment"]["statements"]
    targets = config["theorem_names"]
    require(targets == [s["lean"] for s in entries], "Alignment differs from comparator")
    require(set(targets) <= names and len(targets) == len(set(targets)),
            "Missing or duplicate comparator target")
    source = paper_text(paper)
    require(not re.search(r"^\s*(?:input|include)\{", source, re.M),
            f"Missing backslash before manuscript input in {paper}")
    labels = re.findall(r"\\label\{([^}]+)\}", source)
    require(len(labels) == len(set(labels)), f"Duplicate label in {paper}")
    manuscripts = [s for s in metadata["sources"] if s["relationship"] == "formalizes"]
    require(any(s["location"] == f"docs/paper/{paper}.pdf" for s in manuscripts),
            f"Missing manuscript source for {folder}")
    for item in entries:
        require(item["source"] in labels, f"Missing paper label {item['source']}")
        require(item["module"] == config["solution_module"], "Wrong solution module")
    for key in ("challenge_module", "solution_module"):
        require(config[key] == folder.replace("/", ".") + "." + key.split("_")[0].title(),
                f"Unexpected {key} in {folder}")
        src = text(config[key].replace(".", "/") + ".lean")
        decls = re.findall(r"^theorem\s+(\S+)", src, re.M)
        require(targets == [metadata["alignment"]["namespace"] + "." + d for d in decls],
                f"Comparator coverage differs from {key}")
        if key == "challenge_module":
            require("import AlgorithmAnalysis" not in src, f"Library import in {key}")
        else:
            require(not re.search(r"\b(sorry|admit|native_decide)\b", src),
                    f"Unchecked proof in {key}")
    require(config["enable_nanoda"], "NanoDa is disabled")
    reports = text("scripts/Audit.lean")
    for name in targets:
        require(f"#print axioms {name}\n" in reports, f"No audit entry for {name}")


def library_modules():
    return {"AlgorithmAnalysis", *(".".join(p.relative_to(ROOT).with_suffix("").parts)
                          for p in (ROOT / "AlgorithmAnalysis").rglob("*.lean"))}


def check_layers(imports, exports):
    """Check dependencies reported by Lean, including non-exported imports."""
    library = library_modules()

    def closure(entry, edges):
        seen = set()
        pending = [entry]
        while pending:
            name = pending.pop()
            if name not in seen:
                seen.add(name)
                pending.extend(edges.get(name, ()))
        return seen

    subjects = {name.rsplit(".", 1)[0] for name in library if "." in name}
    for subject in sorted(subjects):
        require(subject in library, f"No public entry point for {subject}")
        files = {name for name in library if name.startswith(subject + ".")}
        missing = files - closure(subject, exports)
        require(not missing, f"Not exported by {subject}: {sorted(missing)}")

    for name in library:
        extra = imports.get(name, set()) - library
        require(not extra, f"Non-library project import in {name}: {sorted(extra)}")

    # Subject boundaries apply to transitive imports, including implementation details.
    dependencies = {
        "Core": (),
        "Arithmetic": ("Core",),
        "RAM": (),
        "Profile": ("Core",),
        "DataStructures": ("Core",),
        "Sequences": ("Core", "DataStructures"),
        "DynamicProgramming": ("Core", "DataStructures", "Sequences"),
        "Graphs.PriorityScan": ("RAM",),
        "Graphs.Rules": ("Core", "RAM", "Graphs.PriorityScan", "Graphs.Traversal"),
        "Graphs.Traversal": ("Core", "Graphs.EdgeArray"),
        "Graphs.Forests.Prim": ("RAM", "Graphs.PriorityScan"),
        "Graphs.Paths.Dijkstra": ("RAM", "Graphs.PriorityScan"),
        "Graphs.Cuts.StoerWagner": ("RAM", "Graphs.PriorityScan"),
        "Graphs.Cuts.NagamochiIbaraki": ("RAM",),
    }
    for subject, deps in dependencies.items():
        entry = "AlgorithmAnalysis." + subject
        require(entry in library, f"Missing subject {entry}")
        allowed = tuple("AlgorithmAnalysis." + s for s in (subject, *deps))
        extra = {m for m in closure(entry, imports)
                 if not any(m == p or m.startswith(p + ".") for p in allowed)}
        require(not extra, f"Unexpected dependencies of {entry}: {sorted(extra)}")


def check_modules(update):
    library = library_modules()
    modules = library | {folder.replace("/", ".") + ".Solution" for folder in PACKAGES}
    for script in ("scripts/Audit.lean", "scripts/Index.lean"):
        if update:
            lines = "".join(f"import all {m}\n" for m in sorted(modules))
            refreshed = re.sub(r"(?:^import all \S+\n)+", lines, text(script), flags=re.M)
            (ROOT / script).write_text(refreshed, encoding="utf-8")
        found = set(re.findall(r"^import all (\S+)", text(script), re.M))
        require(found == modules, f"Check imports of {script} for {found ^ modules}")


@cache
def heading_ids(page):
    source = re.sub(r"^```.*?^```", "", text(page), flags=re.M | re.S)
    headings = re.findall(r"^#{1,6} +(.+)$", source, re.M)
    return {re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-") for h in headings}


@cache
def source_length(path):
    return len(text(path).splitlines())


def markdown_pages():
    for folder, dirs, files in os.walk(ROOT):
        dirs[:] = sorted(set(dirs) - {".git", ".lake", "upstream-check", "notes", ".vscode"})
        for name in sorted(files):
            if name.lower().endswith(".md") and name != "CLAUDE.md":
                yield Path(folder) / name


def check_links():
    for page in markdown_pages():
        for target in re.findall(r"\]\(([^)\s]+)\)", text(page)):
            if "://" in target or target.startswith("mailto:"):
                continue
            path, _, fragment = target.partition("#")
            dest = (page.parent / path).resolve() if path else page
            message = f"Missing target {target} in {page.relative_to(ROOT)}"
            require(dest.is_relative_to(ROOT) and dest.exists(), message)
            if not fragment:
                continue
            if dest.is_dir():
                dest /= "README.md"
            if dest.suffix == ".md":
                require(fragment in heading_ids(dest), message)
            elif dest.suffix == ".lean":
                span = re.fullmatch(r"L(\d+)(?:-L(\d+))?", fragment)
                require(span and 1 <= int(span[1]) <= int(span[2] or span[1])
                        <= source_length(dest), message)


def check_roadmap(locations):
    """Check question identifiers and theorem anchors independently of the renderer."""
    source = text("docs/roadmap.md")
    rows = re.findall(r"^\| (\d+) \|.*?\*\*(Proved|Partial|Open)\*\*(.*)$", source, re.M)
    require(rows and len({int(n) for n, _, _ in rows}) == len(rows),
            "Question identifiers must be distinct")
    links = {(name.split(".")[-1], "../" + mod.replace(".", "/") + f".lean#L{line}")
             for name, (mod, line, kind) in locations.items()
             if kind == "theorem" and mod.startswith("AlgorithmAnalysis.")}
    for n, status, detail in rows:
        refs = re.findall(r"\[`([^`]+)`\]\(([^)]+)\)", detail)
        require(bool(refs) == (status != "Open"), f"Check the proof status for target {n}")
        for ref in refs:
            require(ref in links, f"Stale theorem link for target {n}: {ref}")


def check_examples():
    files = {path.name for path in (ROOT / "examples").glob("*.lean")}
    linked = set(re.findall(r"\]\(([^/()]+\.lean)\)", text("examples/README.md")))
    require(files == linked, f"Check the worked example guide: {sorted(files ^ linked)}")
    for path in markdown_pages():
        page = path.relative_to(ROOT).as_posix()
        examples = re.findall(r"^```lean\n(.+?)^```", text(page), re.M | re.S)
        if page in ("README.md", "docs/analysis.md"):
            require(examples, f"No Lean example in {page}")
        for i, code in enumerate(examples, start=1):
            print(f"Checking {page} snippet {i}", flush=True)
            subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                           input=code, text=True, check=True, cwd=ROOT)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-index", action="store_true")
    args = parser.parse_args()
    check_modules(args.write_index)
    index, names, locations = theorem_index()
    catalog.synchronize(locations, args.write_index)
    if args.write_index:
        (ROOT / "docs/theorems.md").write_text(index, encoding="utf-8")
        return
    require(text("docs/theorems.md") == index, "Run python3 scripts/check_sync.py --write-index")
    for folder, paper in PACKAGES.items():
        check_alignment(names, folder, paper)
    check_links()
    check_roadmap(locations)
    check_examples()
    print("Algorithm links, theorem index, audit imports, alignment and local links agree.")


if __name__ == "__main__":
    main()
