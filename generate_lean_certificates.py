"""Render the checked-in certificates as Lean data. Lean checks the inequalities."""
from pathlib import Path
import json
from collections import defaultdict

from verify_deficit import CERTIFICATES, patterns, edges


def mask(graph):
    return sum(graph[i][j] << bit for bit, (i, j) in enumerate(edges(len(graph))))


def main():
    certs = json.loads(CERTIFICATES.read_text())
    out = [
        "import FractionalDeficit.Local",
        "",
        "namespace FractionalDeficit.Local",
        "set_option Elab.async false",
        "set_option maxHeartbeats 2000000",
        "set_option maxRecDepth 8192",
        "",
        "abbrev Entry := ℕ × ℕ × ℤ × List (ℕ × ℤ)",
        "",
        "def checkEntry (k : ℕ) (e : Entry) : Bool :=",
        "  valid (constraints (decode k e.1) (decode k e.2.1)) e.2.2.1 e.2.2.2",
        "",
    ]
    for k in (5, 6):
        n = 0
        for kind, key, a, b in patterns():
            if len(a) != k:
                continue
            den, multipliers = certs[key]
            terms = ", ".join(f"({i}, {v})" for i, v in multipliers)
            out += [
                f"def entry{k}_{n} : Entry := ({mask(a)}, {mask(b)}, {den}, [{terms}])",
                f"theorem check{k}_{n} : checkEntry {k} entry{k}_{n} = true := by decide",
            ]
            n += 1
        out += [
            "",
            f"def entries{k} : List Entry := ["
            + ", ".join(f"entry{k}_{i}" for i in range(n)) + "]",
            f"theorem checks{k} : (entries{k}.all (checkEntry {k})) = true := by",
            f"  simp only [entries{k}, List.all_cons, List.all_nil, Bool.true_and,",
            "    " + ", ".join(f"check{k}_{i}" for i in range(n)) + "]",
            "",
        ]
    out += ["end FractionalDeficit.Local", ""]
    Path("FractionalDeficit/CertificateData.lean").write_text("\n".join(out))
    groups = defaultdict(list)
    for code in range(1024):
        deg = [0] * 5
        for bit, (i, j) in enumerate(edges(5)):
            if code & (1 << bit):
                deg[i] += 1
                deg[j] += 1
        groups[tuple(deg)].append(code)
    def tree(buckets, indent=2):
        if not buckets:
            return ".empty"
        mid = len(buckets) // 2
        key, codes = buckets[mid]
        left = tree(buckets[:mid], indent + 2)
        right = tree(buckets[mid + 1:], indent + 2)
        space = " " * indent
        return f".node {key} {codes}\n{space}  ({left})\n{space}  ({right})"

    packed = {sum(d << (3 * i) for i, d in enumerate(key)): codes
              for key, codes in groups.items()}
    Path("FractionalDeficit/DegreeData.lean").write_text(
        "import FractionalDeficit.SmallGraphs\n\nnamespace FractionalDeficit.Local\n\n"
        + "inductive DegreeTree where\n  | empty\n"
          "  | node (key : ℕ) (codes : List (Fin 1024)) (left right : DegreeTree)\n\n"
        + "def degreeBuckets : DegreeTree :=\n  " + tree(sorted(packed.items()))
        + "\n\nend FractionalDeficit.Local\n"
    )


if __name__ == "__main__":
    main()
