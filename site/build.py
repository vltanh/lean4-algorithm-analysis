"""Build the portable algorithm catalogue from the registry and its reading notes."""
import argparse
import base64
from functools import cache
from html import escape
import json
from pathlib import Path
import re
import sys
import unicodedata
from urllib.parse import urlsplit

from latex2mathml.converter import convert
import yaml

SITE = Path(__file__).resolve().parent
ROOT = SITE.parent
sys.path.insert(0, str(ROOT / "scripts"))
import catalog

REPO = "https://github.com/vltanh/lean4-algorithm-analysis/blob/main/"
FIELDS = {"time", "space", "work", "storage", "insight", "pseudocode"}


def load(path):
    return yaml.load(path.read_text(encoding="utf-8"), Loader=catalog.UniqueKeys)


def slug(title):
    ascii_title = unicodedata.normalize("NFKD", title.replace("*", " star "))
    ascii_title = "".join(c for c in ascii_title if not unicodedata.combining(c))
    return re.sub("[^a-z0-9]+", "-", ascii_title.lower()).strip("-")


def notation(latex):
    formula = convert(latex, display="inline")
    if "\\" in formula:
        raise ValueError(f"Unrecognized notation in {latex}")
    return formula


def prose(value):
    if value.count("$") % 2:
        raise ValueError(f"Unpaired math delimiter in {value}")
    return "".join(notation(s) if i % 2 else escape(s)
                   for i, s in enumerate(value.split("$")))


@cache
def line_count(file):
    path = (ROOT / file).resolve()
    if not path.is_relative_to(ROOT) or not path.is_file():
        raise ValueError(f"Missing source {file}")
    return len(path.read_bytes().splitlines())


def check_path(path):
    file, _, fragment = path.partition("#")
    length = line_count(file)
    if fragment.startswith("L"):
        span = re.fullmatch(r"L(\d+)(?:-L(\d+))?", fragment)
        if not span or not 1 <= int(span[1]) <= int(span[2] or span[1]) <= length:
            raise ValueError(f"Source line outside of {file}: {fragment}")


def check_link(title, name, url):
    if not isinstance(name, str) or not name.strip() or not isinstance(url, str):
        raise ValueError(f"Invalid reference for {title}")
    parsed = urlsplit(url)
    if parsed.scheme != "https" or not parsed.hostname or re.search(r"\s", url):
        raise ValueError(f"Invalid reading URL for {title}: {url}")
    if url.startswith(REPO):
        check_path(url.removeprefix(REPO))


def locations():
    """Use the declaration links produced by scripts/catalog.py from the Lean index."""
    text = (ROOT / "docs/algorithms.md").read_text(encoding="utf-8")
    paths = {}
    for label, path in re.findall(r"\[([^\[\]\n]+)\]\(\.\./(AlgorithmAnalysis/[^)]+\.lean#L\d+)\)", text):
        name = label.strip("`")
        if paths.setdefault(name, path) != path:
            raise ValueError(f"Ambiguous declaration link for {name}")
        check_path(path)
    return paths


def recipes():
    result = {}
    for path in sorted((SITE / "entries").glob("*.yaml")):
        for title, row in load(path).items():
            if title in result:
                raise ValueError(f"Duplicate procedure for {title}")
            missing = FIELDS - row.keys()
            extra = row.keys() - FIELDS - {"aliases"}
            if missing or extra:
                raise ValueError(f"{title} has missing fields {missing} or unknown fields {extra}")
            if not all(isinstance(v, str) and v.strip() for v in row.values()):
                raise ValueError(f"Expected nonempty text in {title}")
            lines = row["pseudocode"].splitlines()
            if len(lines) < 2 or any("\t" in line or line.rstrip() != line for line in lines):
                raise ValueError(f"Invalid procedure in {title}")
            result[title] = row
    return result


def readings():
    links = {}
    for writers, _, _, sections in sum(catalog.reading_index()[0].values(), []):
        for chapter, section in sections.items():
            for title in section["entries"]:
                check_link(title, chapter, section["url"])
                links.setdefault(title, []).append([f"{writers}, {chapter}", section["url"]])
    return links


def check_case(title, case):
    if not isinstance(case, dict) or case.keys() - {"headline", "text", "sources", "figure"}:
        raise ValueError(f"Invalid worked example for {title}")
    for key in ("headline", "text"):
        if not isinstance(case.get(key), str) or not case[key].strip():
            raise ValueError(f"Missing {key} for {title}")
    if "figure" in case and not re.fullmatch("[a-z]+", case["figure"]):
        raise ValueError(f"Invalid figure name for {title}")
    for name, url in case.get("sources", {}).items():
        check_link(title, name, url)


def entry(area, topic, title, spec, recipe, paths, sources, case):
    names = catalog.names(spec.get("proof", [])) + catalog.validate_cost(spec, title)
    row = dict(recipe, title=title, slug=slug(title), area=area, topic=topic, topicId="topic/" + slug(topic),
               code=spec["code"], file=paths[title], scope=prose(spec["scope"]),
               readings=sources, case=case, example=spec.get("example"),
               proofs=[[key, paths[key]] for key in dict.fromkeys(names)])
    if row["example"]:
        check_path(f'examples/{row["example"]}.lean')
    for field in ("related", "alternative"):
        if field in spec:
            row[field] = [[key, paths[key]] for key in spec[field]]
    if "checked" in spec:
        key = spec["checked"]
        row.update(checker=[key, paths[key]])
    if "upstream" in spec:
        row.update(upstream=f'{catalog.UPSTREAM}/{spec["upstream"]}')
    cost = spec["cost"]
    if isinstance(cost, dict):
        expr = cost["bound"]
        if cost["kind"] == "growth":
            expr = f"O({expr})"
        row.update(kind=catalog.KINDS[cost["kind"]], bound=notation(expr),
                   unit=prose(cost["unit"]))
    else:
        row.update(kind="Checked candidate" if spec.get("checked") else "Correctness")
    return row


def catalogue():
    groups = load(ROOT / "scripts/algorithms.yaml")
    notes, paths, refs = recipes(), locations(), readings()
    cases = load(SITE / "cases.yaml")
    result, seen, topics = [], set(), set()
    for area, problems in groups.items():
        for topic, algorithms in problems.items():
            if slug(topic) in topics:
                raise ValueError(f"Ambiguous topic URL for {topic}")
            topics.add(slug(topic))
            for title, spec in algorithms.items():
                if title not in notes:
                    raise ValueError(f"Missing procedure for {title}")
                if title in cases:
                    check_case(title, cases[title])
                row = entry(area, topic, title, spec, notes.pop(title), paths,
                            refs.get(title, []), cases.pop(title, None))
                if not row["slug"] or row["slug"] in seen:
                    raise ValueError(f"Ambiguous URL for {title}")
                seen.add(row["slug"])
                result.append(row)
    if notes or cases:
        raise ValueError(f"Unknown procedures or cases {notes.keys() | cases.keys()}")
    return result


def document(rows):
    template = (SITE / "index.html").read_text(encoding="utf-8")
    assets = {"STYLE": (SITE / "style.css").read_text(encoding="utf-8"),
              "SCRIPT": "\n".join((SITE / name).read_text(encoding="utf-8")
                                  for name in ("search.js", "illustrations.js", "catalogue.js")),
              "DATA": json.dumps(rows, ensure_ascii=False, separators=(",", ":")).replace("<", r"\u003c"),
              "LICENSES": "\n".join(escape(path.read_text(encoding="utf-8"))
                                     for path in sorted((SITE / "fonts").glob("*-OFL.txt")))}
    for font in sorted((SITE / "fonts").glob("*.woff2")):
        if not font.with_name(font.stem + "-OFL.txt").is_file():
            raise ValueError(f"Missing license for {font.name}")
        url = "data:font/woff2;base64," + base64.b64encode(font.read_bytes()).decode()
        assets["STYLE"] = assets["STYLE"].replace(font.name, url)
    markers = r"<!-- ([A-Z]+) -->"
    if sorted(re.findall(markers, template)) != sorted(assets):
        raise ValueError("Template slots do not match catalogue assets")
    return re.sub(markers, lambda m: assets[m[1]], template)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / ".lake/site")
    args = parser.parse_args()
    html = document(catalogue())
    args.output.mkdir(parents=True, exist_ok=True)
    target = args.output / "index.html"
    target.write_text(html, encoding="utf-8")
    print(target)


if __name__ == "__main__":
    main()
