"""Build the problem hierarchy from Lean source locations and the algorithm catalog."""
from collections import Counter
from pathlib import Path
import re

import yaml

ROOT = Path(__file__).resolve().parents[1]
HEADING = "## Algorithms by problem"
UPSTREAM = ("https://github.com/formal-network-science/lean4-nagamochi1992/blob/"
            "8b0d817a1ef2a510cde1fa489c44a80cf36e13da")


class UniqueKeys(yaml.SafeLoader):
    def construct_mapping(self, node, deep=False):
        keys = Counter(self.construct_object(key) for key, _ in node.value)
        if any(n > 1 for n in keys.values()):
            raise ValueError(f"Duplicate catalog key in {node.start_mark}")
        return super().construct_mapping(node, deep=deep)


def anchor(title):
    if not re.fullmatch(r"[A-Za-z0-9]+(?: [A-Za-z0-9]+)*", title):
        raise ValueError(f"Use plain words for the heading {title!r}")
    return title.lower().replace(" ", "-")


def render(locations):
    groups = yaml.load((ROOT / "scripts/algorithms.yaml").read_text(encoding="utf-8"),
                       Loader=UniqueKeys)
    headings = set()

    def section(title, prefix=""):
        ref = anchor(title)
        if not prefix:
            if ref in headings:
                raise ValueError(f"Duplicate heading {title}")
            headings.add(ref)
        return f"[{title}]({prefix}#{ref})"

    def link(name, kind, label=None, base="../"):
        full = name if name in locations else f"AlgorithmAnalysis.{name}"
        if full not in locations:
            raise ValueError(f"Unknown Lean declaration {name}")
        module, line, actual = locations[full]
        if actual != kind or module.startswith("Palomar."):
            raise ValueError(f"Expected a library {kind} for {name}, got {actual} in {module}")
        source = module.replace(".", "/") + f".lean#L{line}"
        short = name.removeprefix("Nagamochi1992.External.FredmanTarjan1984.")
        display = label or f"`{short}`"
        return f"[{display}]({base}{source})"

    brief = [
        HEADING, "",
        "Follow **area → problem → algorithm**. Each algorithm links to its Lean definition. "
        "The [catalog](docs/algorithms.md) pairs the code with proofs, assumptions and cost units. "
        "A † marks a checked candidate and a ‡ marks a program whose graph proof is upstream.", "",
    ]
    contents = []
    body = []
    for area, problems in groups.items():
        brief.append(f"* **{section(area, 'docs/algorithms.md')}**")
        contents.append(f"* **{section(area)}**")
        body += [f"## {area}", ""]
        for problem, algorithms in problems.items():
            contents.append(f"  * {section(problem)}")
            body += [f"### {problem}", "",
                     "| Algorithm and source | Correctness and cost | Proof or certificate |",
                     "| --- | --- | --- |"]
            links = []
            for label, entry in algorithms.items():
                if set(entry) - {"code", "proof", "scope", "checked", "upstream", "related", "alternative"}:
                    raise ValueError(f"Unknown catalog field for {label}")
                code, scope = entry["code"], entry["scope"]
                if not scope or "|" in scope or "\n" in scope:
                    raise ValueError(f"Invalid Markdown cell for {label}")
                checked = entry.get("checked")
                upstream = entry.get("upstream")
                if upstream and checked:
                    raise ValueError(f"Conflicting proof types for {label}")
                marker = "†" if checked else "‡" if upstream else ""
                links.append(link(code, "definition", label, "") + marker)
                proofs = entry.get("proof", [])
                if isinstance(proofs, str):
                    proofs = [proofs]
                refs = [link(name, "theorem") for name in proofs]
                if checked:
                    refs.append("Checked by " + link(checked, "definition"))
                if upstream:
                    refs.append(f"[Graph proof]({UPSTREAM}/{upstream})")
                if not refs or not (proofs or upstream):
                    raise ValueError(f"Missing proof reference for {label}")
                source = link(code, "definition", label)
                source += marker
                for ref in entry.get("related", []):
                    source += "<br>" + link(ref, "definition")
                if "alternative" in entry:
                    refs.append("Checked variant† " + " → ".join(
                        link(ref, "definition") for ref in entry["alternative"]))
                body.append(f"| {source} | {scope} | {'<br>'.join(refs)} |")
            body.append("")
            brief.append(f"  * **{section(problem, 'docs/algorithms.md')}** · " + ", ".join(links))

    catalog = [
        "# Algorithms by problem", "",
        "Choose an area and a problem below. Each algorithm name opens its definition. "
        "The right column links to the corresponding Lean declarations. "
        "The [result guide](results.md) gives detailed bounds and the "
        "[theorem index](theorems.md) lists the supporting lemmas.", "",
        "* **Direct** entries concern the specified algorithm, under the stated hypotheses.",
        "* **† Checked** entries give a candidate and a certificate test. "
        "A total procedure may fall back to a different solver. "
        "A successful check gives no running-time guarantee for the candidate.",
        "* **‡ Upstream** entries link local programs to graph-level proofs in the "
        "[pinned development](verification.md). These cut programs use loopless "
        "undirected multigraphs on at least two vertices.", "",
        "A cost is measured in the indicated operations. A proof about the value alone "
        "leaves the cost unspecified. In graph problems `n` counts vertices, `m` edges "
        "and `M` stored arcs. For a list `n` denotes its length. "
        "The prefix `AlgorithmAnalysis.` is omitted from library names where applicable.", "",
        "## Contents", "", *contents, "", *body,
    ]
    return "\n".join(brief) + "\n", "\n".join(catalog)


def synchronize(locations, write):
    brief, catalog = render(locations)
    readme = ROOT / "README.md"
    current = readme.read_text(encoding="utf-8")
    start = current.index(HEADING + "\n")
    stop = current.index("\n## ", start + len(HEADING))
    for path, expected in ((ROOT / "docs/algorithms.md", catalog),
                           (readme, current[:start] + brief + current[stop:])):
        if write:
            path.write_text(expected, encoding="utf-8")
        elif path.read_text(encoding="utf-8") != expected:
            raise SystemExit(f"Refresh {path.name} with python3 scripts/check_sync.py --write-index")
