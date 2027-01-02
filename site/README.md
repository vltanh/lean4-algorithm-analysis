# Algorithm catalogue

[Browse the catalogue](https://vltanh.me/algorithm-analysis/) · [Worked cases](https://vltanh.me/algorithm-analysis/#cases) · [Reading guide](https://vltanh.me/algorithm-analysis/#guide)

Search by problem, abbreviation, algorithm or Lean declaration. An entry pairs pseudocode with time and space estimates, assumptions and links to the implementation and its proofs. The estimates describe the displayed pseudocode. The Lean statement specifies the event, bound or other property that it proves. For example, a linear bound on membership calls can coexist with quadratic work on lists.

## Build

In a Python environment with Python 3.10 or later, run these commands at the repository root.

```bash
python3 -m pip install -r site/requirements.txt
python3 site/build.py
```

Open `.lake/site/index.html` directly. The page embeds the data, search code, styles, fonts and licenses. It uses the browser’s MathML support. Searches and saved entries stay in the browser. Links to source code and readings require a network connection.

To publish, place the built file at `standalone/algorithm-analysis/index.html` in [the website repository](https://github.com/vltanh/vltanh.github.io). The standalone page plugin serves it at `/algorithm-analysis/`. Topic, search and article links use URL fragments, so the same page handles a direct visit and a reload.

## Edit an entry

* [The registry](../scripts/algorithms.yaml) determines titles, subjects, order, scope, costs and evidence. Its [generated catalogue](../docs/algorithms.md) supplies the Lean source locations. After a Lean declaration or the registry changes, run `lake build` and `python3 scripts/check_sync.py --write-index`.
* In [entries](entries/), key each procedure by its exact registry title. Use `time` and `space` for concise bounds, `work` and `storage` for the derivations, `pseudocode` for the indented procedure and `insight` for a condition or edge case. The optional `aliases` field holds comma-separated search terms.
* [Worked examples](cases.yaml) use the same titles. Give each example a headline and a literal text block with one paragraph per line. Optional sources map descriptive labels to HTTPS links. An optional figure names a renderer in [illustrations.js](illustrations.js).
* Describe the representation, randomness, preprocessing and input parameters the estimate depends on. Charge space for materialized results and live working storage. Explain any departure from the [guide](https://vltanh.me/algorithm-analysis/#guide), including large arithmetic operands and shared data.
* Use [the Lean examples](../examples/) for executable witnesses. Keep the distinction between a finite test and a theorem for arbitrary inputs explicit.

## Check in Chromium

```bash
python3 -m pip install -r site/test-requirements.txt
python3 -m playwright install --only-shell chromium
python3 site/build.py
python3 site/test.py
```

Set `CHROME_PATH` to use an installed Chromium executable. Pass a URL to `site/test.py` to exercise a published page. The checks open articles at desktop and phone widths, exercise search, saved entries, navigation and figures, and compare the displayed text and proof links with the page data.
