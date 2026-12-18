"""Search published research results and keep the bilingual README in sync."""
import argparse
import json
from pathlib import Path
import re
import unicodedata

ROOT = Path(__file__).resolve().parent
MARKER = "<!-- catalog -->"


def links(mapping):
    return " · ".join(f"[{label}]({path})" for label, path in mapping.items())


def render(data):
    fields = data["fields"]
    groups = {key: {} for key in fields}
    seen = {"fields"}
    body = []
    for project in data["projects"]:
        if not project["results"]:
            raise ValueError("A project needs a supported result")
        for entry in [project, *project["results"]]:
            key = entry["id"]
            if not re.fullmatch("[a-z][a-z0-9-]*", key) or key in seen:
                raise ValueError(f"Invalid or duplicate ID {key}")
            seen.add(key)
            sources = entry["links"] if entry is project else entry["evidence"]
            if not sources or not all(entry[k] for k in ("title", "title_zh", "keywords")):
                raise ValueError(f"Missing metadata for {key}")
            for path in sources.values():
                if not (ROOT / path).is_file():
                    raise ValueError(f"Missing evidence {path}")
            body.append(f'<a id="{key}"></a>')
            if entry is project:
                body.extend([f'## {entry["title"]}', f'**{entry["title_zh"]}**',
                             links(sources), entry["status"], entry["model"], entry["model_zh"]])
            else:
                if not entry["fields"] or not entry["claim"] or not entry["claim_zh"]:
                    raise ValueError(f"Incomplete result {key}")
                for field in entry["fields"]:
                    groups[field][key] = "#" + key
                body.extend([f'### {entry["title"]}', f'**{entry["title_zh"]}**',
                             entry["claim"], entry["claim_zh"], links(sources)])
            body.append(" · ".join(entry["keywords"]))
    table = ['<a id="fields"></a>\n\n## 学科索引 · Fields', '',
             '| Field · 学科 | Results · 成果 |', '| --- | --- |']
    for field, entries in groups.items():
        if entries:
            table.append(f"| {fields[field]} | {links(entries)} |")
    return "\n".join(table) + "\n\n" + "\n\n".join(body) + "\n"


def normalize(s):
    return unicodedata.normalize("NFKC", s).casefold().translate(
        str.maketrans({"–": "-", "−": "-", "‑": "-"}))


def search(data, terms, field):
    for project in data["projects"]:
        context = {k: v for k, v in project.items() if k != "results"}
        for result in project["results"]:
            if field and field not in result["fields"]:
                continue
            labels = [data["fields"][f] for f in result["fields"]]
            text = normalize(json.dumps([context["id"], context["keywords"], result, labels], ensure_ascii=False))
            if all(normalize(term) in text for term in terms):
                yield {"project": context, **result}


def main():
    data = json.loads((ROOT / "catalog.json").read_text(encoding="utf-8"))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("terms", nargs="*", help="Match every term, quote exact phrases")
    parser.add_argument("--field", choices=data["fields"])
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--json", action="store_true")
    mode.add_argument("--build", action="store_true", help="Regenerate the README index")
    mode.add_argument("--check", action="store_true", help="Check records, paths and README")
    args = parser.parse_args()
    if args.build or args.check:
        readme = ROOT / "README.md"
        old = readme.read_text(encoding="utf-8")
        if old.count(MARKER) != 1:
            parser.error("Expected one catalog marker in README.md")
        new = old.split(MARKER)[0] + MARKER + "\n\n" + render(data)
        if args.build:
            readme.write_text(new, encoding="utf-8")
        elif new != old:
            parser.error("Stale index. Run python3 search.py --build")
        return
    results = list(search(data, args.terms, args.field))
    if args.json:
        print(json.dumps({"base_url": data["base_url"], "results": results}, ensure_ascii=False, indent=2))
        return
    if not results:
        print("No matches · 未找到结果")
    for item in results:
        print(f'[{item["id"]}] {item["title"]}\n{item["title_zh"]}')
        print(f'{item["claim"]}\n{item["claim_zh"]}')
        print(data["base_url"] + "README.md#" + item["id"], end="\n\n")


if __name__ == "__main__":
    main()
