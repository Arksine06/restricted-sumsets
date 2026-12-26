"""Check the proof library and the advertised results from a project checkout."""
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def run(*command):
    proc = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf8", errors="replace")
    if proc.returncode:
        raise SystemExit(proc.stdout or f"Failed with exit {proc.returncode}: {command}")
    return proc.stdout


def main():
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf8"))
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    if set(config["permitted_axioms"]) != allowed:
        raise SystemExit("Check the permitted axioms in comparator.json")
    sources = [ROOT / "Restricted.lean", ROOT / "Solution.lean", *sorted((ROOT / "Restricted").glob("*.lean"))]
    for path in sources:
        text = path.read_text(encoding="utf8")
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|sorryAx)\b", text):
            raise SystemExit(f"Unexpected escape hatch or axiom in {path.name}")
        if re.search(r"^.*\bimport\s+(?:all\s+)?Challenge\b", text, re.M):
            raise SystemExit("The proof must not import Challenge")
    print(run("lean", "--version").strip(), flush=True)
    build = run("lake", "build", "Solution")
    if re.search(r"warning: (?:Restricted[./\\]|Solution\.lean)", build):
        raise SystemExit(build)
    print("Built Solution and its proof dependencies.", flush=True)
    output = run("lake", "env", "lean", "-DwarningAsError=true", "Audit.lean")
    names = re.findall(r"^#print axioms (\S+)", (ROOT / "Audit.lean").read_text(encoding="utf8"), re.M)
    if not set(config["theorem_names"]).issubset(names):
        raise SystemExit("Some comparison targets have no axiom report")
    for name in names:
        match = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^]]*)\]", output)
        if not match:
            if f"'{name}' does not depend on any axioms" not in output:
                raise SystemExit(f"Missing axiom result for {name}")
        elif set(map(str.strip, match.group(1).split(","))) - allowed:
            raise SystemExit(f"Unexpected axiom for {name}: {match.group(1)}")
    print(f"Checked {len(names)} axiom reports including all comparison targets.", flush=True)
    report = run("lake", "env", "lean", "-DwarningAsError=true", "verify/AllDeclarations.lean")
    modules = {f"Restricted.{f.stem}" for f in (ROOT / "Restricted").glob("*.lean")} | {"Restricted"}
    seen = set(re.findall(r"^(Restricted(?:\.\w+)?) \d+ \d+$", report, re.M))
    if seen != modules or "PASS: all library declarations checked" not in report:
        raise SystemExit(report)
    print("\n".join(report.strip().splitlines()[-3:]))


if __name__ == "__main__":
    main()
