#!/usr/bin/env python3
"""
Automated verification & hygiene audit for local-field-self-affine-dimension.

Usage:
  python scripts/verify_lean_audit.py --static-only   # Fast static checks (CI Job 1)
  python scripts/verify_lean_audit.py                 # Full static + live lake build + live #print axioms (CI Job 2)
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
PAPER_TEX = ROOT / "paper" / "main.tex"
README_MD = ROOT / "README.md"
ZENODO_JSON = ROOT / ".zenodo.json"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

BANNED_LEAN_PATTERNS = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\bnative_decide\b", "native_decide"),
    (r"^\s*(?:private\s+|public\s+|local\s+)?axiom\b", "custom axiom"),
    (r"\bunsafe\b", "unsafe"),
    (r"@\[implemented_by\b", "implemented_by"),
    (r"^\s*(?:private\s+|public\s+|noncomputable\s+)?partial\b", "partial"),
    (r"^\s*(?:private\s+|public\s+)?opaque\b", "opaque"),
    (r"@\[extern\b", "extern"),
]

PRIVACY_PATTERNS = [
    (r"C:\\Users\\", "Windows user path"),
    (r"f:\\AntiGravity", "Local workspace path"),
    (r"F:\\AntiGravity", "Local workspace path"),
    (r"/Users/", "macOS user path"),
    (r"/home/[a-zA-Z0-9_-]+/", "Linux user path"),
    (r"\bfwb45\b", "Local username leak"),
    (r"[A-Za-z0-9._%+-]+@(?:gmail|outlook|hotmail|qq|163|icloud)\.com", "Private email"),
]


def strip_lean_comments(text: str) -> str:
    """Remove Lean block comments /- ... -/ (nested) and line comments -- ..."""
    out = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        if depth == 0 and ch == '"' and (i == 0 or text[i - 1] != "\\"):
            in_str = not in_str
            out.append(ch)
            i += 1
        elif not in_str and i + 1 < n and text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif not in_str and depth > 0 and i + 1 < n and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0 and not in_str and i + 1 < n and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif depth == 0:
            out.append(ch)
            i += 1
        else:
            if ch == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def audit_lean_static() -> tuple[list[str], dict]:
    errors: list[str] = []
    stats = {"files": {}, "total_lines": 0, "theorems": []}

    lakefile = LEAN_DIR / "lakefile.toml"
    if not lakefile.exists():
        errors.append("Missing lean/lakefile.toml")
    else:
        lf_text = lakefile.read_text(encoding="utf-8")
        if "autoImplicit = false" not in lf_text:
            errors.append("lean/lakefile.toml must set autoImplicit = false")
        if "relaxedAutoImplicit = false" not in lf_text:
            errors.append("lean/lakefile.toml must set relaxedAutoImplicit = false")

    lean_files = sorted(
        p for p in LEAN_DIR.rglob("*.lean")
        if ".lake" not in p.parts
    )
    if not lean_files:
        errors.append("No .lean files found under lean/")
        return errors, stats

    thm_re = re.compile(r"^\s*(?:public\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_']+)\b", re.MULTILINE)

    for lf in lean_files:
        raw = lf.read_bytes()
        if raw.startswith(b"\xef\xbb\xbf"):
            errors.append(f"UTF-8 BOM detected in {lf.relative_to(ROOT)}")
        text = raw.decode("utf-8")
        lines = text.splitlines()
        rel = str(lf.relative_to(ROOT)).replace("\\", "/")
        if lf.name != "AxiomsCheck.lean":
            stats["files"][rel] = len(lines)
            stats["total_lines"] += len(lines)

        stripped = strip_lean_comments(text)
        for pat, label in BANNED_LEAN_PATTERNS:
            for m in re.finditer(pat, stripped, flags=re.MULTILINE):
                line_no = stripped[: m.start()].count("\n") + 1
                errors.append(f"Banned Lean token '{label}' in {rel}:{line_no}")

        if lf.parent.name == "LocalFieldSelfAffine":
            for m in thm_re.finditer(stripped):
                stats["theorems"].append(f"LocalFieldSelfAffine.{m.group(1)}")
            for m in re.finditer(r"\(_[A-Za-z0-9_]+\s*:", stripped):
                line_no = stripped[: m.start()].count("\n") + 1
                errors.append(f"Unused underscore-prefixed parameter '{m.group(0)}' in {rel}:{line_no}")

    # Ensure every public theorem in LocalFieldSelfAffine/*.lean is checked in AxiomsCheck.lean
    axioms_check = LEAN_DIR / "AxiomsCheck.lean"
    if not axioms_check.exists():
        errors.append("Missing lean/AxiomsCheck.lean")
    else:
        ac_text = axioms_check.read_text(encoding="utf-8")
        checked = set(re.findall(r"#print\s+axioms\s+([A-Za-z0-9_.']+)", ac_text))
        for thm in stats["theorems"]:
            if thm not in checked:
                errors.append(f"Theorem {thm} missing from lean/AxiomsCheck.lean")

    return errors, stats


def audit_latex() -> tuple[list[str], dict]:
    errors: list[str] = []
    info: dict = {}
    if not PAPER_TEX.exists():
        errors.append("Missing paper/main.tex")
        return errors, info

    raw = PAPER_TEX.read_bytes()
    text = raw.decode("utf-8")
    info["lines"] = len(text.splitlines())
    info["bytes"] = len(raw)

    # 1. Pure ASCII check
    non_ascii = [(i + 1, ch, ord(ch)) for i, line in enumerate(text.splitlines()) for ch in line if ord(ch) > 127]
    if non_ascii:
        sample = ", ".join(f"L{ln}:U+{cp:04X}" for ln, _, cp in non_ascii[:10])
        errors.append(f"paper/main.tex contains {len(non_ascii)} non-ASCII chars ({sample})")

    # 2. Strip LaTeX comments (unescaped %)
    clean_lines = []
    for line in text.splitlines():
        m = re.search(r"(?<!\\)%", line)
        clean_lines.append(line[: m.start()] if m else line)
    clean = "\n".join(clean_lines)

    # 3. Brace balance (ignoring \{ and \})
    depth = 0
    min_depth = 0
    i = 0
    while i < len(clean):
        if clean[i] == "\\" and i + 1 < len(clean):
            i += 2
            continue
        if clean[i] == "{":
            depth += 1
        elif clean[i] == "}":
            depth -= 1
            if depth < min_depth:
                min_depth = depth
        i += 1
    if depth != 0 or min_depth < 0:
        errors.append(f"Unbalanced braces in paper/main.tex (final_depth={depth}, min_depth={min_depth})")

    # 4. Environment balance
    env_stack: list[tuple[str, int]] = []
    for m in re.finditer(r"\\(begin|end)\{([^}]+)\}", clean):
        kind, env = m.group(1), m.group(2)
        ln = clean[: m.start()].count("\n") + 1
        if kind == "begin":
            env_stack.append((env, ln))
        else:
            if not env_stack or env_stack[-1][0] != env:
                top = env_stack[-1] if env_stack else ("<empty>", 0)
                errors.append(f"Mismatched \\end{{{env}}} at L{ln} (expected {top[0]} from L{top[1]})")
            else:
                env_stack.pop()
    for env, ln in env_stack:
        errors.append(f"Unclosed \\begin{{{env}}} at L{ln}")

    # 5. Labels & refs
    labels = re.findall(r"\\label\{([^}]+)\}", clean)
    seen_labels: set[str] = set()
    for lb in labels:
        if lb in seen_labels:
            errors.append(f"Duplicate \\label{{{lb}}} in paper/main.tex")
        seen_labels.add(lb)
    refs = re.findall(r"\\(?:eq)?ref\{([^}]+)\}", clean)
    for r in refs:
        if r not in seen_labels:
            errors.append(f"Undefined \\ref{{{r}}} in paper/main.tex")

    # 6. Citations & bibitems
    bibs = set(re.findall(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}", clean))
    cites: set[str] = set()
    for grp in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", clean):
        for key in grp.split(","):
            k = key.strip()
            if k:
                cites.add(k)
    for k in sorted(cites - bibs):
        errors.append(f"Missing \\bibitem{{{k}}} for \\cite in paper/main.tex")
    for k in sorted(bibs - cites):
        errors.append(f"Uncited \\bibitem{{{k}}} in paper/main.tex")

    info["labels"] = len(seen_labels)
    info["bibitems"] = len(bibs)
    info["cited"] = len(cites)

    # 7. Ensure temporary paper/sections directory does not remain
    if (ROOT / "paper" / "sections").exists():
        errors.append("Temporary directory paper/sections/ still exists; delete after merging into paper/main.tex")

    return errors, info


def audit_markdown_tilde() -> list[str]:
    errors: list[str] = []
    if not README_MD.exists():
        errors.append("Missing README.md")
        return errors
    text = README_MD.read_text(encoding="utf-8")
    in_fence = False
    for idx, line in enumerate(text.splitlines(), start=1):
        if line.strip().startswith("```"):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        # Strip inline code spans `...`
        outside = re.sub(r"`[^`]*`", "", line)
        # Strip escaped \~
        outside = outside.replace(r"\~", "")
        if "~" in outside:
            errors.append(f"Bare half-width '~' outside code in README.md:{idx}: {line.strip()[:80]}")
    return errors


def audit_privacy() -> list[str]:
    errors: list[str] = []
    scan_exts = {".tex", ".md", ".lean", ".py", ".yml", ".yaml", ".toml", ".json", ".txt"}
    for p in ROOT.rglob("*"):
        if not p.is_file():
            continue
        if ".lake" in p.parts or ".git" in p.parts or "__pycache__" in p.parts:
            continue
        if p.suffix not in scan_exts:
            continue
        if p.name == "verify_lean_audit.py":
            continue
        rel = str(p.relative_to(ROOT)).replace("\\", "/")
        try:
            text = p.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue
        for pat, desc in PRIVACY_PATTERNS:
            if re.search(pat, text):
                errors.append(f"Privacy leak ({desc}) in {rel}")
    return errors


def audit_lean_live(expected_theorems: list[str]) -> tuple[list[str], int]:
    errors: list[str] = []
    # 1. Clean lake build
    res = subprocess.run(
        ["lake", "build"],
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if res.returncode != 0:
        errors.append(f"lake build failed (exit {res.returncode}):\n{res.stdout}\n{res.stderr}")
        return errors, 0
    combined_build = res.stdout + "\n" + res.stderr
    if re.search(r"(?i)\bwarning:", combined_build):
        errors.append(f"Compiler warning detected during lake build:\n{combined_build}")

    # 2. Live #print axioms verification
    res_ax = subprocess.run(
        ["lake", "env", "lean", "AxiomsCheck.lean"],
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if res_ax.returncode != 0:
        errors.append(f"AxiomsCheck.lean failed (exit {res_ax.returncode}):\n{res_ax.stdout}\n{res_ax.stderr}")
        return errors, 0

    out = res_ax.stdout
    # Parse both "'Name' depends on axioms: [a, b, c]" and "'Name' does not depend on any axioms"
    found: dict[str, set[str]] = {}
    for m in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", out, flags=re.DOTALL):
        name = m.group(1).strip()
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        found[name] = axs
    for m in re.finditer(r"'([^']+)'\s+does not depend on any axioms", out):
        found[m.group(1).strip()] = set()

    if not found:
        errors.append("No '#print axioms' output parsed from AxiomsCheck.lean")
        return errors, 0

    for thm in expected_theorems:
        if thm not in found:
            errors.append(f"Missing live #print axioms output for {thm}")
        else:
            extra = found[thm] - ALLOWED_AXIOMS
            if extra:
                errors.append(f"Disallowed axioms for {thm}: {sorted(extra)}")

    return errors, len(found)


def main() -> int:
    parser = argparse.ArgumentParser(description="Audit Lean 4, LaTeX, Markdown, and privacy hygiene.")
    parser.add_argument("--static-only", action="store_true", help="Skip live lake build and #print axioms.")
    args = parser.parse_args()

    all_errors: list[str] = []

    lean_errs, lean_stats = audit_lean_static()
    all_errors.extend(lean_errs)
    print(f"[LEAN-STATIC] files={len(lean_stats['files'])}, total_lines={lean_stats['total_lines']}, public_theorems={len(lean_stats['theorems'])}, errors={len(lean_errs)}")

    tex_errs, tex_info = audit_latex()
    all_errors.extend(tex_errs)
    print(f"[LATEX-AUDIT] lines={tex_info.get('lines', 0)}, labels={tex_info.get('labels', 0)}, cites={tex_info.get('cited', 0)}/{tex_info.get('bibitems', 0)}, errors={len(tex_errs)}")

    md_errs = audit_markdown_tilde()
    all_errors.extend(md_errs)
    print(f"[README-AUDIT] errors={len(md_errs)}")

    priv_errs = audit_privacy()
    all_errors.extend(priv_errs)
    print(f"[PRIVACY-AUDIT] errors={len(priv_errs)}")

    if not args.static_only:
        live_errs, checked_cnt = audit_lean_live(lean_stats["theorems"])
        all_errors.extend(live_errs)
        print(f"[LEAN-LIVE] verified_axioms={checked_cnt}/{len(lean_stats['theorems'])}, errors={len(live_errs)}")

    if all_errors:
        print("\nAUDIT FAILED:")
        for e in all_errors:
            print(f"  - {e}")
        return 1

    print("\nALL AUDITS PASSED (0 ERRORS).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
