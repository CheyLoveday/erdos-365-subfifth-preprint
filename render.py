"""Render one E365 edition with the pinned Subquarter production profile."""
from __future__ import annotations

import argparse
from datetime import date
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory


READER = "markdown+tex_math_dollars+tex_math_single_backslash+gfm_auto_identifiers-smart-superscript"
BUNDLE = "https://relay.fullyjustified.net/default_bundle_v33.tar"
DIAGNOSTICS = ("Overfull", "Missing character", "Undefined control", "LaTeX Error")


def command(args, *, cwd=None, stdin=None, env=None):
    result = subprocess.run(
        args, cwd=cwd, input=stdin, env=env, text=True, capture_output=True,
        timeout=180, check=False,
    )
    if result.returncode:
        raise RuntimeError(f"{args[0]} exited {result.returncode}\n{result.stderr}\n{result.stdout}")
    return result.stdout


def github_math(value):
    if isinstance(value, list):
        return [github_math(child) for child in value]
    if not isinstance(value, dict):
        return value
    if value.get("t") == "Math":
        kind, formula = value["c"]
        formula = formula.replace(r"\operatorname{", r"\mathrm{")
        formula = re.sub(r"\\tag\{([^}]+)\}", r"\\qquad\\text{(\1)}", formula)
        if kind["t"] == "DisplayMath":
            markdown = f"\n```math\n{formula}\n```\n"
        else:
            markdown = f"$`{formula}`$"
        return {"t": "RawInline", "c": ["markdown", markdown]}
    return {key: github_math(child) for key, child in value.items()}


def render(source_dir, output_dir):
    manuscript = source_dir / "MANUSCRIPT.md"
    companion = source_dir / "LAMPORT_COMPANION.md"
    metadata = json.loads((source_dir / "edition.json").read_text())
    edition_day = date.fromisoformat(metadata["edition_date"])
    epoch = str((edition_day - date(1970, 1, 1)).days * 86400)
    for args, expected in [(["pandoc", "--version"], "pandoc 3.9.0.2"),
                           (["tectonic", "--version"], "Tectonic 0.16.9")]:
        actual = command(args).splitlines()[0]
        if actual != expected:
            raise ValueError(f"Expected {expected}. Found {actual}.")

    article_digest = sha256(manuscript.read_bytes()).hexdigest()
    companion_digest = sha256(companion.read_bytes()).hexdigest()
    template = Path(__file__).with_name("paper.latex").resolve()
    env = dict(os.environ, SOURCE_DATE_EPOCH=epoch, TZ="UTC")

    with TemporaryDirectory(prefix="e365-render-") as temp:
        build = Path(temp)
        provenance = build / "provenance.tex"
        provenance.write_text(
            "\\section*{Source and reproduction}\n"
            "The editable source of this reading edition is \\path{MANUSCRIPT.md}.\\par\n"
            f"\\noindent Source SHA-256: \\path{{{article_digest}}}.\\par\n"
            "\\noindent Generate from the package root with "
            "\\verb|python3 -B render.py --out-dir .|.\n",
            encoding="utf-8",
        )
        tex = command(
            ["pandoc", "--sandbox", "-f", READER, "-t", "latex", "-s", "--wrap=none",
             "--template", str(template), "-A", str(provenance), str(manuscript)]
        )
        (build / "article.tex").write_text(tex, encoding="utf-8")
        command(
            ["tectonic", "--only-cached", "--untrusted", "--bundle", BUNDLE,
             "--keep-logs", "--outdir", str(build), "article.tex"],
            cwd=build, env=env,
        )
        log = (build / "article.log").read_text(encoding="utf-8", errors="replace")
        defects = [line for line in log.splitlines() if any(term in line for term in DIAGNOSTICS)]
        if defects:
            raise RuntimeError("\n".join(defects))

        ast = json.loads(command(["pandoc", "--sandbox", "-f", READER, "-t", "json", str(companion)]))
        rendered = command(
            ["pandoc", "--sandbox", "-f", "json", "-t", "gfm+tex_math_dollars", "--wrap=none"],
            stdin=json.dumps(github_math(ast), ensure_ascii=False),
        )
        output_dir.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(build / "article.pdf", output_dir / "preprint.pdf")
        (output_dir / "PROOF_NOTES.md").write_text(
            "> Generated reading copy. Edit the Lamport companion and rebuild.\n\n"
            "<!-- Source: LAMPORT_COMPANION.md\n"
            f"Source SHA-256: {companion_digest}\n"
            "Generation: python3 -B render.py --out-dir .\n-->\n\n"
            + rendered,
            encoding="utf-8",
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, default=Path("."))
    parser.add_argument("--out-dir", type=Path, required=True)
    args = parser.parse_args()
    render(args.source_dir.resolve(), args.out_dir.resolve())
