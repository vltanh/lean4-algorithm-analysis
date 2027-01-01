"""Render algorithm and complexity guides from the same problem tree and Lean index."""
from collections import Counter
from pathlib import Path
import re

import yaml

ROOT = Path(__file__).resolve().parents[1]
OVERVIEW = "## Complexity results"
HEADING = "## Algorithms by problem"
UPSTREAM = ("https://github.com/formal-network-science/lean4-nagamochi1992/blob/"
            "8b0d817a1ef2a510cde1fa489c44a80cf36e13da")
KINDS = {
    "exact": "Exact",
    "upper": "Upper bound",
    "sharp": "Sharp maximum",
    "amortized": "Amortized bound",
    "growth": "Order bound",
    "minimum": "Minimum",
    "probability": "Probability",
    "quality": "Approximation",
    "limit": "Limiting value",
    "regret": "Regret",
}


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


def cell(value, label):
    if not isinstance(value, str) or not value.strip() or "|" in value or "\n" in value:
        raise ValueError(f"Invalid Markdown cell for {label}: {value!r}")
    return value


def names(value):
    return [value] if isinstance(value, str) else value


def validate_cost(entry, label):
    cost = entry.get("cost")
    if entry.get("checked"):
        if cost != "checked":
            raise ValueError(f"A checked candidate needs an explicit checked status: {label}")
        return []
    if cost == "correctness" and not entry.get("upstream"):
        return []
    if not isinstance(cost, dict) or cost.get("kind") not in KINDS:
        raise ValueError(f"Missing or invalid cost classification for {label}")
    fields = {"kind", "bound", "unit"}
    if not entry.get("upstream"):
        fields.add("proof")
    if "highlight" in cost:
        fields.update(("highlight", "order"))
        if "summary" in cost:
            fields.add("summary")
    if set(cost) != fields:
        raise ValueError(f"Check cost fields for {label}: {set(cost) ^ fields}")
    for field in fields - {"proof"}:
        cell(cost[field], label)
    proofs = names(cost.get("proof", []))
    if not proofs and not entry.get("upstream"):
        raise ValueError(f"Missing cost proof for {label}")
    return proofs


def notation(link):
    return [
        "## Reading the bounds", "",
        "* **Exact** gives the charge on every specified input. **Upper bound** allows "
        "smaller charges. **Sharp maximum** includes an attaining input under the stated "
        "conditions. **Amortized** includes the change in potential.",
        "* **Minimum** gives a necessary and attainable size or number of operations. "
        "A repair bound counts restored edges. These quantities measure the output.",
        "* **Approximation**, **regret**, **probability** and **limiting value** describe "
        "the quality or distribution of a result. Their units are given in the same row.",
        "* **Correctness only** records a result without a cost claim. "
        "**† Checked** proves a statement "
        "about a certificate or a wrapper. A fallback may run a different algorithm.",
        "* **‡ Upstream** links the RAM program to a [pinned graph proof](verification.md) "
        "for loopless undirected multigraphs with at least two vertices.", "",
        "### Notation", "",
        r"* Unless a row specifies otherwise, $n$ counts vertices or input entries, "
        r"$m$ counts edges with multiplicity, $s$ counts starts "
        r"including repetitions, $M$ counts stored arcs and $D$ counts distinct directed "
        r"arcs. $M_R$ counts stored arcs leaving reached vertices. For a matrix, count "
        r"only present arcs in $M$. For flow, $A$ counts "
        + link("Flow.active", "definition", "eligible oriented pairs")
        + ", excluding loops, pairs entering the source and pairs leaving the sink.",
        r"* $L(n)=\lceil\log_2 n\rceil$ and $\ell(n)=\lfloor\log_2 n\rfloor$, both zero "
        r"at zero. $T(n)=nL(n)+1-2^{L(n)}$ is the mergesort comparison budget. "
        "Subtraction of natural numbers stops at zero.",
        r"* The " + link("Permute.budget", "definition", "permutation budget")
        + r" satisfies $P(0)=1$ and $P(j+1)=(j+1)(1+P(j))$. The "
        + link("Assign.budget", "definition", "assignment budget")
        + r" satisfies $B(m,0)=1$ and $B(m,j+1)=m(1+B(m,j))$.",
        r"* For price optimization, $V$ is the number of points in the box and $H(k,V)$ "
        "is the " + link("Profile.Partition.bound", "definition", "partition bound")
        + r", the smaller of $B(k,V)$ and $1+k\sum_{i=0}^{V-1} p_k(i)$, where $p_k(i)$ "
        "counts set partitions into at most $k$ blocks.",
        r"* For a finite system, $C(r)$ counts the "
        + link("Profile.Network.run_cost", "theorem", "candidates")
        + " in the first $r$ rounds. Each round charges the exits and one candidate "
        "per arc and point on its "
        "destination frontier in the preceding round.", "",
    ]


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
        full = "AlgorithmAnalysis." + name.removeprefix("AlgorithmAnalysis.")
        if full not in locations:
            raise ValueError(f"Unknown Lean declaration {name}")
        module, line, actual = locations[full]
        if actual != kind or module.startswith("Palomar."):
            raise ValueError(f"Expected a library {kind} for {name}, got {actual} in {module}")
        source = module.replace(".", "/") + f".lean#L{line}"
        short = name.removeprefix("AlgorithmAnalysis.")
        display = label or f"`{short}`"
        return f"[{display}]({base}{source})"

    targets = {}
    sources = {}
    chapters = {}
    books = yaml.load((ROOT / "scripts/books.yaml").read_text(encoding="utf-8"),
                      Loader=UniqueKeys)
    for book, readings in books.items():
        authors = book.rsplit(", ", 1)[0]
        for chapter, spec in readings.items():
            if set(spec) != {"url", "entries"}:
                raise ValueError(f"Expected a URL and algorithm list in {book}: {chapter}")
            url, labels = spec["url"], spec["entries"]
            if (not re.fullmatch(r"https://[^\s()]+", url) or not isinstance(labels, list)
                    or not labels or len(labels) != len(set(labels))):
                raise ValueError(f"Invalid reading in {book}: {chapter}")
            for label in labels:
                chapters.setdefault(label, []).append(f"[{authors}, {chapter}]({url})")
    overview = [
        OVERVIEW, "",
        "The [full tables](docs/complexity.md) give formulas, assumptions and proof links "
        "by problem. The growth column summarizes the indicated charge. Only operations "
        "in that unit count. **Exact** refers to the formula in the linked theorem. "
        "**Attainment** links to a worst case.", "",
        r"Here $n$ counts vertices or items, $M$ stored arcs, $m$ edges or the other input "
        r"length, $s$ starts and $A$ eligible oriented pairs. The segment tree has height "
        r"$h$ and the knapsack has capacity $c$.", "",
        "| Algorithm | Growth | Counted work | Lean result |",
        "| --- | --- | --- | --- |",
    ]
    brief = [
        HEADING, "",
        "Follow **area → problem → algorithm**. Each algorithm links to its Lean definition. "
        "The [catalog](docs/algorithms.md) pairs the code with proofs and assumptions. "
        "A † marks a checked candidate and a ‡ marks a program whose graph proof is upstream. "
        "The [textbook guide](docs/roadmap.md#textbooks) starts from a chapter.", "",
        " · ".join(f"[{area}](docs/algorithms.md#{anchor(area)})" for area in groups), "",
    ]
    contents, body, costs = [], [], []
    for area, problems in groups.items():
        brief.append(f"* **{section(area, 'docs/algorithms.md')}**")
        contents.append(f"* **{section(area)}**")
        body += [f"## {area}", ""]
        costs += [f"## {area}", ""]
        for problem, algorithms in problems.items():
            contents.append(f"  * {section(problem)}")
            ref = anchor(problem)
            guide = (f" · [Questions and readings](roadmap.md#{ref})"
                     if any("target" in entry for entry in algorithms.values()) else "")
            body += [f"### {problem}", "", f"[Complexity table](complexity.md#{ref}){guide}", "",
                     "| Algorithm and source | Correctness and cost | Proof or certificate |",
                     "| --- | --- | --- |"]
            costs += [f"### {problem}", "", f"[Specifications and assumptions](algorithms.md#{ref}){guide}", "",
                      "| Algorithm and source | Result | Value or count | Unit and scope | Lean evidence |",
                      "| --- | --- | --- | --- | --- |"]
            links = []
            for label, entry in algorithms.items():
                allowed = {"code", "proof", "scope", "checked", "upstream", "related",
                           "alternative", "cost", "target", "example"}
                target = entry.get("target")
                if "target" in entry and (type(target) is not int or target < 1):
                    raise ValueError(f"Invalid reading ID for {label}")
                if label in sources:
                    raise ValueError(f"Duplicate algorithm label: {label}")
                if set(entry) - allowed:
                    raise ValueError(f"Unknown catalog field for {label}")
                code = entry["code"]
                scope = cell(entry["scope"], label)
                checked = entry.get("checked")
                upstream = entry.get("upstream")
                if upstream and checked:
                    raise ValueError(f"Conflicting proof types for {label}")
                marker = "†" if checked else "‡" if upstream else ""
                links.append(link(code, "definition", cell(label, label), "") + marker)
                proofs = names(entry.get("proof", []))
                if not (proofs or upstream):
                    raise ValueError(f"Missing proof reference for {label}")
                cost_proofs = validate_cost(entry, label)
                refs = [link(name, "theorem") for name in dict.fromkeys(proofs + cost_proofs)]
                if target is not None:
                    area_name, topic, scopes, evidence = targets.setdefault(
                        target, (area, problem, [], []))
                    if (area, problem) != (area_name, topic):
                        raise ValueError(f"Reading {target} is split across problems")
                    scopes.append(scope)
                    for theorem in dict.fromkeys(proofs + cost_proofs):
                        evidence.append(link(theorem, "theorem", "`" + theorem.split(".")[-1] + "`"))
                if checked:
                    refs.append("Checked by " + link(checked, "definition"))
                if upstream:
                    refs.append(f"[Graph proof]({UPSTREAM}/{upstream})")
                source = link(code, "definition", label) + marker
                sources[label] = source
                if "example" in entry:
                    name = entry["example"]
                    if (not isinstance(name, str) or not re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", name)
                            or not (ROOT / "examples" / f"{name}.lean").is_file()):
                        raise ValueError(f"Unknown example for {label}: {name}")
                    source += f"<br>[Worked example](../examples/{name}.lean)"
                if label in chapters:
                    scope += "<br>Reading · " + " · ".join(chapters[label])
                for ref_name in entry.get("related", []):
                    source += "<br>" + link(ref_name, "definition")
                cost = entry["cost"]
                if isinstance(cost, dict):
                    kind = KINDS[cost["kind"]]
                    bound = cost["bound"]
                    if cost["kind"] == "growth":
                        bound = f"O({bound})"
                    evidence = refs if upstream else [link(p, "theorem") for p in cost_proofs]
                    unit = cost["unit"]
                    costs.append(f"| {source} | {kind} | ${bound}$ | {unit} | "
                                 f"{'<br>'.join(evidence)} |")
                    if "highlight" in cost:
                        unit = cost.get("summary", unit)
                        title = link(code, "definition", cost["highlight"], "")
                        proof = (f"[{kind}]({UPSTREAM}/{upstream})" if upstream else
                                 link(cost_proofs[0], "theorem", kind, ""))
                        if cost["kind"] == "sharp" and len(cost_proofs) > 1:
                            proof = (link(cost_proofs[0], "theorem", "Bound", "") + " · "
                                     + link(cost_proofs[1], "theorem", "Attainment", ""))
                        overview.append(f"| {title} | $O({cost['order']})$ | {unit} | {proof} |")
                else:
                    kind = "Checked" if checked else "Correctness only"
                    detail = "Certificate or wrapper" if checked else "Result specification"
                    costs.append(f"| {source} | {kind} | n/a | {detail} | {refs[0]} |")
                if "alternative" in entry:
                    refs.append("Checked variant† " + " → ".join(
                        link(name, "definition") for name in entry["alternative"]))
                body.append(f"| {source} | {scope} | {'<br>'.join(refs)} |")
            body.append("")
            costs.append("")
            brief.append(f"  * **{section(problem, 'docs/algorithms.md')}** · " + ", ".join(links))
        brief.append("")

    unknown = set(chapters) - sources.keys()
    if unknown:
        raise ValueError(f"Unknown algorithms in textbook readings: {sorted(unknown)}")
    readings, authors_list = [], []
    for book, sections in books.items():
        authors, title = book.rsplit(", ", 1)
        ref = anchor(authors.replace(",", ""))
        authors_list.append(f"[{authors}](#{ref})")
        readings.extend([f"### {authors}", "", f"*{title}*", ""])
        for chapter, spec in sections.items():
            links = ", ".join(sources[k] for k in spec["entries"])
            readings.append(f"* [{chapter}]({spec['url']}) · {links}")
        readings.append("")
    readings[:0] = [" · ".join(authors_list), ""]

    catalog = [
        "# Algorithms by problem", "",
        "Choose an area and a problem below. Each algorithm name opens its definition. "
        "A [worked example](../examples/) shows how to use the algorithm in a Lean file. "
        "The right column links to the corresponding Lean declarations. "
        "Compare [complexity tables](complexity.md), [textbook readings](roadmap.md#textbooks) "
        "and the [result guide](results.md). The "
        "[theorem index](theorems.md) lists the supporting lemmas.", "",
        "* **Direct** entries concern the stated model. It can be an executable "
        "procedure, a recurrence, a relational run or an analysis with oracle costs. "
        "The scope column gives its hypotheses.",
        "* **† Checked** entries give a candidate and a certificate test. "
        "A total procedure may fall back to a different solver. "
        "A successful check gives no running-time guarantee for the candidate.",
        "* **‡ Upstream** entries link local programs to graph-level proofs in the "
        "[pinned development](verification.md). These cut programs use loopless "
        "undirected multigraphs on at least two vertices.", "",
        "A cost is measured in the indicated operations. A proof about the value alone "
        "leaves the cost unspecified. Unless a row specifies otherwise, `n` counts "
        "vertices or input entries, `m` edges with multiplicity, `M` stored arcs and "
        "`D` distinct directed arcs. "
        "The prefix `AlgorithmAnalysis.` is omitted from library names where applicable.", "",
        "## Contents", "", *contents, "", *body,
    ]
    complexity = [
        "# Complexity results by problem", "",
        "Compare bounds in the same unit. The source column links to the algorithm "
        "and any separate procedure that records its cost. In that case, the Lean "
        "result relates the measured output to the algorithm. Read the [specifications](algorithms.md) "
        "for input representations and the [guide](results.md) for proof ideas.", "",
        "**Example.** On a graph with parallel arcs, DFS counts pops for every stored "
        "outgoing entry of a reached vertex. Kosaraju visits all vertices and its transpose "
        "stores only distinct arcs. The cost of constructing that transpose is outside "
        "the DFS count.", "",
        "[Reading the bounds](#reading-the-bounds) · [Notation](#notation) · "
        "[Using a bound in Lean](analysis.md) · [Textbook readings](roadmap.md#textbooks)", "",
        "## Contents", "", *contents, "", *notation(link), *costs,
    ]
    return ("\n".join(overview + [""] + brief), "\n".join(catalog),
            "\n".join(complexity), roadmap(targets, readings))


def roadmap(targets, readings):
    """Keep the question text and citations, grouping the answers by catalog topic."""
    source = (ROOT / "docs/roadmap.md").read_text(encoding="utf-8")
    pattern = re.compile(
        r"^(\| (\d+) \| [^|\n]+ \| [^|\n]+?)"
        r"(?:<br><br>\*\*Model\.\*\* [^|\n]+)? \| \*\*(Proved|Partial)\*\* [^|\n]*\|$",
        re.M,
    )
    questions = {}
    for line in source.splitlines():
        if not re.match(r"^\|\s*\d+", line):
            continue
        row = pattern.fullmatch(line)
        if row is None:
            raise ValueError(f"Malformed course question: {line[:70]}")
        question, number, status = row.groups()
        if int(number) in questions:
            raise ValueError(f"Duplicate question {number}")
        questions[int(number)] = (question, status)
    if questions.keys() != targets.keys():
        raise ValueError(f"Unmatched catalog questions: {sorted(questions.keys() ^ targets.keys())}")

    groups = {}
    for number, (area, problem, scopes, refs) in targets.items():
        question, status = questions[number]
        row = (f"{question}<br><br>**Model.** {' '.join(scopes)} | "
               f"**{status}** {' '.join(dict.fromkeys(refs))} |")
        groups.setdefault(area, {}).setdefault(problem, []).append(row)

    lines = [
        "# Textbooks and questions by problem", "",
        "[Catalog](algorithms.md) · [Complexity results](complexity.md) · "
        "[Textbooks](#textbooks) · [Questions](#questions) · [Course key](#course-key)", "",
        "## Textbooks", "",
        "Each chapter links to the book, its contents, a companion site or course material. "
        "Each algorithm links to a Lean definition. The [catalog](algorithms.md) states "
        "the exact variant and hypotheses. For example, the [sliding minimum](algorithms.md#sliding-windows) "
        "can use the handbook’s monotone deque or a queue of aggregates. The "
        "[comparison table](complexity.md#sliding-windows) distinguishes key comparisons "
        "from calls to a lifted operation.",
        "", *readings, "## Questions", "",
        " · ".join(f"[{area}](#{anchor(area)})" for area in groups), "",
        "Each number identifies a question. The model describes the claim proved in Lean. "
        "It can have additional hypotheses, restrict the operations counted or examine "
        "an external argument. A proof about a proposed argument need not establish its "
        "conclusion. The letters identify [course readings](#course-key).", "",
    ]
    for area, problems in groups.items():
        lines += [f"### {area}", ""]
        for problem, rows in problems.items():
            ref = anchor(problem)
            lines += [
                f"#### {problem}", "",
                f"[Algorithms and proofs](algorithms.md#{ref}) · [Complexity](complexity.md#{ref})",
                "", "| ID | Problem and reading | Question and model | Status and proof |",
                "| ---: | --- | --- | --- |", *rows, "",
            ]
    key = source[source.index("## Course key\n"):]
    return "\n".join(lines + [key])


def synchronize(locations, write):
    brief, catalog, complexity, readings = render(locations)
    readme = ROOT / "README.md"
    current = readme.read_text(encoding="utf-8")
    start = current.index(OVERVIEW + "\n")
    end = current.index(HEADING + "\n", start)
    stop = current.index("\n## ", end + len(HEADING))
    for path, expected in ((ROOT / "docs/roadmap.md", readings),
                           (ROOT / "docs/algorithms.md", catalog),
                           (ROOT / "docs/complexity.md", complexity),
                           (readme, current[:start] + brief + current[stop:])):
        if write:
            path.write_text(expected, encoding="utf-8")
        elif path.read_text(encoding="utf-8") != expected:
            raise SystemExit(f"Refresh {path.name} with python3 scripts/check_sync.py --write-index")
