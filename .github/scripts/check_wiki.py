#!/usr/bin/env python3
"""Check the wiki pages in docs/ before they are published.

GitHub wikis are a flat namespace: a page's slug is its file name without the
extension, and pages link to each other by bare slug. This checks that

- docs/ is flat (no Markdown in subdirectories, which the wiki would not serve),
- every bare-slug link points at a page that exists,
- every page is listed in the sidebar.

Usage: check_wiki.py [DOCS_DIR]
"""

import re
import sys
from pathlib import Path

# [text](target) with no title; images excluded by the lookbehind.
LINK = re.compile(r"(?<!!)\[[^\]]*\]\(([^)\s]+)\)")
FENCE = re.compile(r"^(```|~~~)")
# Pages GitHub renders around every page rather than as pages of their own.
CHROME = {"_Sidebar", "_Footer", "_Header"}


def links(text: str):
    """Yield (line number, target) for links outside fenced code blocks."""
    fenced = False
    for number, line in enumerate(text.splitlines(), start=1):
        if FENCE.match(line.strip()):
            fenced = not fenced
            continue
        if fenced:
            continue
        for match in LINK.finditer(line):
            yield number, match.group(1)


def is_page_link(target: str) -> bool:
    """A bare slug: not a URL, an anchor, a mail link or a file path."""
    return not (
        "://" in target
        or target.startswith(("#", "mailto:"))
        or "/" in target
        or "." in target
    )


def main() -> int:
    docs = Path(sys.argv[1] if len(sys.argv) > 1 else "docs")
    pages = {path.stem: path for path in sorted(docs.glob("*.md"))}
    errors = []

    if "Home" not in pages:
        errors.append(f"{docs}/Home.md is missing; the wiki needs a home page")

    for nested in sorted(docs.glob("*/**/*.md")):
        errors.append(f"{nested}: wiki pages must sit directly in {docs}/")

    linked_from_sidebar = set()
    for slug, path in pages.items():
        for number, target in links(path.read_text(encoding="utf-8")):
            if not is_page_link(target):
                continue
            page = target.split("#", 1)[0]
            if page not in pages:
                errors.append(f"{path}:{number}: link to missing page '{target}'")
            if slug == "_Sidebar":
                linked_from_sidebar.add(page)

    if "_Sidebar" in pages:
        for slug in pages.keys() - CHROME - linked_from_sidebar:
            errors.append(f"{pages[slug]}: not listed in {docs}/_Sidebar.md")

    for error in sorted(errors):
        print(f"::error::{error}")
    if errors:
        return 1
    print(f"{len(pages)} wiki pages checked, all links resolve.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
