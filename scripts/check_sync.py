"""Check public statements, the theorem index, audit coverage and documentation links."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import subprocess

import yaml

ROOT = Path(__file__).resolve().parents[1]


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
    for row in rows.splitlines():
        module, line, name = row.split("\t")
        groups[module].append((int(line), name))
    output = [
        "# Theorems by module", "",
        "Use the [problem guide](results.md) to choose an algorithm. "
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
    return "\n".join(output), names


def check_alignment(names):
    config = json.loads(text("Palomar/comparator.json"))
    metadata = yaml.safe_load(text("Palomar/formalization.yaml"))
    entries = metadata["alignment"]["statements"]
    targets = config["theorem_names"]
    require(targets == [s["lean"] for s in entries], "Alignment differs from comparator")
    require(set(targets) <= names and len(targets) == len(set(targets)),
            "Missing or duplicate comparator target")
    labels = set(re.findall(r"\\label\{([^}]+)\}", text("docs/paper/main.tex")))
    for item in entries:
        require(item["source"] in labels, f"Missing paper label {item['source']}")
        require(item["module"] == config["solution_module"], "Wrong solution module")
    for key in ("challenge_module", "solution_module"):
        src = text(config[key].replace(".", "/") + ".lean")
        decls = re.findall(r"^theorem\s+(\S+)", src, re.M)
        require(targets == [metadata["alignment"]["namespace"] + "." + d for d in decls],
                f"Comparator coverage differs from {key}")
    require(config["enable_nanoda"], "NanoDa is disabled")
    reports = text("scripts/Audit.lean")
    for name in targets:
        require(f"#print axioms {name}\n" in reports, f"No audit entry for {name}")


def check_modules():
    modules = {"GraphRAM", "Palomar.Solution"}
    modules.update(".".join(p.relative_to(ROOT).with_suffix("").parts)
                   for p in (ROOT / "GraphRAM").rglob("*.lean"))
    for script in ("scripts/Audit.lean", "scripts/Index.lean"):
        found = set(re.findall(r"^import all (\S+)", text(script), re.M))
        require(found == modules, f"Check imports of {script} for {found ^ modules}")


def check_links():
    for path in [ROOT / "README.md", *(ROOT / "docs").glob("*.md")]:
        for target in re.findall(r"\]\(([^)\s]+)\)", path.read_text(encoding="utf-8")):
            if "://" in target or target.startswith("#"):
                continue
            require((path.parent / target.split("#")[0]).exists(),
                    f"Missing target {target} in {path.name}")


def check_examples():
    for page in ("README.md", "docs/analysis.md"):
        examples = re.findall(r"^```lean\n(.+?)^```", text(page), re.M | re.S)
        require(examples, f"No Lean example in {page}")
        for code in examples:
            subprocess.run(["lake", "env", "lean", "--stdin"], input=code, text=True,
                           check=True, cwd=ROOT)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-index", action="store_true")
    args = parser.parse_args()
    check_modules()
    index, names = theorem_index()
    if args.write_index:
        (ROOT / "docs/theorems.md").write_text(index, encoding="utf-8")
        return
    require(text("docs/theorems.md") == index, "Run python3 scripts/check_sync.py --write-index")
    check_alignment(names)
    check_links()
    check_examples()
    print("Theorem index, audit imports, alignment and local links agree.")


if __name__ == "__main__":
    main()
