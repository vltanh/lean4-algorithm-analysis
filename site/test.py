"""Exercise the portable catalogue in a browser, including direct article links."""
import argparse
import os
from pathlib import Path

from playwright.sync_api import expect, sync_playwright

DEFAULT = Path(__file__).resolve().parents[1] / ".lake/site/index.html"


def check_search(page):
    problems = page.evaluate("""() => records.flatMap(row => {
      const errors = [];
      if (findRows("all", row.title)[0] !== row) errors.push(row.title);
      if (!findRows("all", row.code).includes(row)) errors.push(row.code);
      return errors;
    })""")
    assert not problems, problems
    for query, name in [
        ("DFS", "Depth-first search"), ("0-1 bfs", "0–1 BFS"), ("LIS", "increasing"),
        ("A* reopening", "A* with reopening"), ("dijkstra’s", "Dijkstra"),
        ("FloydWarshall", "Floyd–Warshall"), ("KMP", "Morris"), ("SPFA", "FIFO"),
        ("KDTree.unique_worst", "k-d tree"), ("floor_sum", "Signed affine floor sum"),
    ]:
        page.fill("#query", query)
        expect(page.locator(".entry-name").first).to_contain_text(name)
    page.fill("#query", "space: O(1)")
    assert page.evaluate('displayed.length > 0 && displayed.every(r => r.index.space.includes("o(1)"))')
    page.fill("#query", "Djikstra")
    page.locator(".empty a", has_text="dijkstra").click()
    expect(page.locator(".entry-name").first).to_contain_text("Dijkstra")
    page.fill("#query", '<img src=x onerror="alert(1)">')
    expect(page.locator(".empty")).to_be_visible()
    expect(page.locator("main img")).to_have_count(0)
    page.press("#query", "Escape")
    expect(page.locator("#query")).to_have_value("")


def check_articles(page):
    errors = page.evaluate("""() => {
      const errors = [];
      for (const row of records) {
        showArticle(row);
        for (const d of content.querySelectorAll("details")) d.open = true;
        const check = (condition, field) => {
          if (!condition) errors.push([row.slug, field]);
        };
        check(content.querySelector("h1").textContent === row.title, "heading");
        check(content.querySelector("code").textContent === row.pseudocode.trimEnd(), "procedure");
        const analysis = content.querySelector(".analysis").textContent;
        for (const key of ["time", "work", "space", "storage"]) check(analysis.includes(row[key]), key);
        check(content.querySelector(".evidence a").href === repo + row.file, "source");
        const proofs = [...content.querySelectorAll(".proofs a")].map(a => a.href);
        for (const [name, link] of row.proofs) check(proofs.includes(repo + link), name);
        if (row.bound) check(content.querySelector(".claim math"), "MathML");
        if (row.case) check(content.querySelector(".finding").textContent.includes(row.case.headline), "example");
        const slider = document.getElementById("range");
        if (row.case?.figure) {
          for (let v = +slider.min; v <= +slider.max; v++) {
            slider.value = v;
            slider.dispatchEvent(new Event("input"));
            check(document.querySelector("output").textContent === String(v), "range control");
            check(!/NaN|undefined|Infinity/.test(document.querySelector("figure").textContent), "figure");
            check(document.documentElement.scrollWidth <= innerWidth, "figure width");
            const box = content.querySelector(".box-figure svg");
            if (box) {
              const markers = [...box.querySelectorAll(":scope > circle")];
              check(markers.length === 3, "site and corner markers");
              const bounds = markers.map(c => c.getBoundingClientRect());
              for (const [i, a] of bounds.entries()) {
                for (const b of bounds.slice(i + 1)) {
                  check(Math.hypot(a.x - b.x, a.y - b.y) > a.width + 8, "separate markers");
                }
              }
            }
          }
        }
        check(document.documentElement.scrollWidth <= innerWidth, "page width");
        const pre = content.querySelector("pre");
        check(pre.scrollWidth <= pre.clientWidth + 1, "code width");
      }
      return errors;
    }""")
    assert not errors, errors


def check_navigation(page, url, mobile):
    def browse():
        if mobile:
            page.click("#browse")

    page.goto(url)
    page.wait_for_selector(".open")
    page.evaluate("document.fonts.ready")
    assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
    row = page.locator('.open[href="#read/linear-repricing"]')
    row.evaluate('a => a.scrollIntoView({block:"center"})')
    original = page.evaluate("scrollY")
    if mobile:
        expect(page.locator("#browse")).to_be_in_viewport(ratio=1)
        browse()
        last = page.locator("#topics a").last
        last.scroll_into_view_if_needed()
        expect(last).to_be_in_viewport(ratio=1)
        page.keyboard.press("Escape")
        expect(page.locator("#topics")).to_be_hidden()
        assert abs(page.evaluate("scrollY") - original) <= 1
    row.click()
    expect(page.locator("h1")).to_have_text("Linear repricing")
    page.go_back()
    expect(row).to_be_focused()
    page.wait_for_function("pos => Math.abs(scrollY - pos) <= 1", arg=original)

    page.keyboard.press("/")
    expect(page.locator("#query")).to_be_focused()
    page.keyboard.type("bfs")
    page.keyboard.press("ArrowDown")
    expect(page.locator(".open").first).to_be_focused()
    page.keyboard.press("ArrowUp")
    page.keyboard.press("Enter")
    expect(page.locator("h1")).to_contain_text("Breadth-first")
    page.click("#copy")
    page.wait_for_function('["Copied", "Selected"].includes(document.getElementById("copy").textContent)')
    page.click(".bookmark")
    page.click(".back")
    expect(page.locator("#query")).to_have_value("bfs")
    page.click("#clear")
    browse()
    page.click('#topics a[href="#saved"]')
    expect(page.locator(".open")).to_have_count(1)
    page.click(".bookmark")
    expect(page.locator(".empty h2")).to_have_text("No saved algorithms yet")
    browse()
    page.select_option("#jump", label="Disjoint sets")
    expect(page.locator("h1")).to_have_text("Disjoint sets")
    browse()
    page.click('#topics a[href="#cases"]')
    page.click('.open[href="#read/a-star-with-reopening/example"]')
    page.wait_for_function("""() => {
      const bottom = document.querySelector("#browse").getBoundingClientRect().bottom ||
        document.querySelector("header").getBoundingClientRect().bottom;
      const top = document.querySelector(".finding")?.getBoundingClientRect().top;
      return top >= bottom && top <= bottom + 28;
    }""")
    page.click('.controls button:last-child')
    expect(page.locator(".explanation")).to_contain_text("Reopen F")
    page.click(".example-title")
    page.wait_for_function("scrollY === 0")
    page.click("#theme")
    expect(page.locator("html")).to_have_attribute("data-theme", "dark")
    page.click("#guide")
    expect(page.locator(".guide")).to_be_visible()
    page.reload()
    expect(page.locator("html")).to_have_attribute("data-theme", "dark")
    page.goto(url + "#read/trie-erasure/example")
    expect(page.locator(".finding h2")).to_contain_text("absent")
    page.click(".back")
    expect(page.locator("h1")).to_have_text("Counterexamples")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("url", nargs="?", default=DEFAULT.as_uri())
    args = parser.parse_args()
    with sync_playwright() as browser_api:
        browser = browser_api.chromium.launch(executable_path=os.environ.get("CHROME_PATH"))
        for width in (1366, 393, 320):
            errors, requests = [], []
            page = browser.new_page(viewport={"width": width, "height": 852}, color_scheme="light")
            page.on("pageerror", lambda e: errors.append(str(e)))
            page.on("request", lambda r: requests.append(r.url))
            page.set_default_timeout(10000)
            check_navigation(page, args.url, width < 880)
            page.click(".brand")
            expect(page.locator("h1")).to_have_text("Algorithm catalogue")
            if width == 1366:
                check_search(page)
            check_articles(page)
            assert not errors, errors
            if args.url.startswith("file:"):
                assert not [u for u in requests if u.startswith(("https:", "http:"))]
            page.close()
        browser.close()
    print("Catalogue navigation, search, articles and interactive examples passed.")


if __name__ == "__main__":
    main()
