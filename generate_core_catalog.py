"""Generate isomorphism maps for the equitable cores. Lean checks all maps and coverage."""
from collections import defaultdict
from itertools import permutations
from pathlib import Path

from verify_deficit import edges


def mask(n, predicate):
    return sum(int(predicate(i, j)) << k for k, (i, j) in enumerate(edges(n)))


def permute_mask(n, m, permutation):
    inv = [permutation.index(i) for i in range(n)]
    address = {edge: k for k, edge in enumerate(edges(n))}
    return mask(n, lambda i, j: m >> address[tuple(sorted((inv[i], inv[j])))] & 1)


def swaps(p):
    q = list(range(len(p)))
    result = []
    for i in range(len(p)):
        if q[i] != p[i]:
            u, v = q[i], p[i]
            result.append((u, v))
            q = [v if x == u else u if x == v else x for x in q]
    assert q == list(p)
    return "[" + ", ".join(f"({i}, {j})" for i, j in result) + "]"


def partitions(n):
    for parts in ([n], [2, n - 2], [3, 3], [2, 2, 2]):
        if sum(parts) == n:
            yield tuple(c for c, size in enumerate(parts) for _ in range(size))


def graph_key(n, color, code):
    adjacency = [[0] * n for _ in range(n)]
    for k, (i, j) in enumerate(edges(n)):
        adjacency[i][j] = adjacency[j][i] = code >> k & 1
    counts = tuple(sum(adjacency[i][j] for j in range(n) if color[j] == color[c])
                   for c in range(n) for i in range(n))
    if any(counts[c * n + i] != counts[c * n + j]
           for c in range(n) for i in range(n) for j in range(i)
           if color[i] == color[j]):
        return None
    triangles = sum(adjacency[i][j] * adjacency[j][k] * adjacency[k][i]
                    for i in range(n) for j in range(n) for k in range(n))
    return triangles, counts


def generate(n, output):
    witness = {}
    layouts = []
    perms = list(permutations(range(n)))
    for tag, color in enumerate(partitions(n)):
        partition = mask(n, lambda i, j: color[i] == color[j])
        preserve = [p for p in perms if all(color[i] == color[p[i]] for i in range(n))]
        for p in perms:
            code = permute_mask(n, partition, p)
            inverse = tuple(p.index(i) for i in range(n))
            witness.setdefault(code, (tag, inverse))
        groups = defaultdict(list)
        for code in range(1 << len(edges(n))):
            key = graph_key(n, color, code)
            if key is not None:
                groups[key].append(code)
        reps = []
        maps = []
        for (triangles, counts), codes in groups.items():
            rep = min(codes)
            key = triangles
            for degree in counts:
                key = 8 * key + degree
            reps.append((key, rep))
            for code in codes:
                p = next(p for p in preserve if permute_mask(n, code, p) == rep)
                maps.append((code, p))
        name = f"layout{n}_{tag}"
        layouts.append((name, color))
        output.extend([f"def {name} : Layout {n} := ⟨{partition}, {sorted(reps)}, [",
                       ",\n".join(f"  ({code}, {swaps(p)})" for code, p in sorted(maps)), "]⟩", ""])
    output.extend([f"def layouts{n} : List (Layout {n}) := [{', '.join(name for name, _ in layouts)}]", "",
                   f"def normalizations{n} : List (Normalization {n}) := [",
                   ",\n".join(f"  ({code}, {tag}, {swaps(p)})" for code, (tag, p) in sorted(witness.items())),
                   "]", ""])
    return layouts


def obstruction_search(n, color):
    address = {edge: k for k, edge in enumerate(edges(n))}

    def bit(i, j):
        return 0 if i == j else 1 << address[tuple(sorted((i, j)))]

    if color is None:
        conditions = [(0, sum(bit(i, j) for j in range(n)), f"(.isolated {i})")
                      for i in range(n)]
        conditions += [(bit(i, j) | bit(j, k), bit(i, k), f"(.transitive {i} {j} {k})")
                       for i, j, k in permutations(range(n), 3) if i < k]

        def reject(pos, neg):
            return next((w for p, q, w in conditions if p & pos == p and q & neg == q), None)
    else:
        conditions = []
        for c in sorted(set(color)):
            rep = color.index(c)
            for i, j in edges(n):
                if color[i] != color[j]:
                    continue
                left = sum(bit(i, k) for k in range(n) if color[k] == c)
                right = sum(bit(j, k) for k in range(n) if color[k] == c)
                conditions.extend([(left, right, f"({rep}, {i}, {j})"),
                                   (right, left, f"({rep}, {j}, {i})")])

        def reject(pos, neg):
            return next((w for p, q, w in conditions
                         if (p & pos).bit_count() > (q & ~neg).bit_count()), None)
    return reject


def emit_coverage(n, color, name, accept, reject, sound, witness_type, output):
    width = len(edges(n))
    obstruction = obstruction_search(n, color)

    def explore(bit, pos, neg):
        witness = obstruction(pos, neg)
        if witness is not None:
            return f".prune {witness}"
        if bit == width:
            return ".full"
        return bit, explore(bit + 1, pos, neg | 1 << bit), explore(bit + 1, pos | 1 << bit, neg)

    def render(tree, indent=0):
        if isinstance(tree, str):
            return tree
        bit, zero, one = tree
        space = " " * (indent + 2)
        return f".split {bit}\n{space}({render(zero, indent+2)})\n{space}({render(one, indent+2)})"

    def certify(tree, pos, neg, depth):
        if depth == 5 or isinstance(tree, str):
            fragment = f"{name}_p{pos}_n{neg}"
            output.extend([
                f"private def {fragment} : Cover ({witness_type} {n}) := {render(tree)}",
                f"private theorem {fragment}_ok :",
                f"    {fragment}.check {width} ({accept}) ({reject}) {pos} {neg} = true := by decide",
                "",
            ])
            return fragment, f"{fragment}_ok"
        bit, zero, one = tree
        zero_name, zero_ok = certify(zero, pos, neg | 1 << bit, depth + 1)
        one_name, one_ok = certify(one, pos | 1 << bit, neg, depth + 1)
        return (f".split {bit} ({zero_name}) ({one_name})",
                f"Cover.check_split ({zero_ok}) ({one_ok})")

    tree, proof = certify(explore(0, 0, 0), 0, 0, 0)
    output.extend([
        f"private def {name}_cover : Cover ({witness_type} {n}) := {tree}",
        f"private theorem {name}_cover_ok :",
        f"    {name}_cover.check {width} ({accept}) ({reject}) 0 0 = true :=",
        f"  {proof}",
        f"theorem {name}_check : ∀ x : Fin {1 << width}, {accept} x.val = true :=",
        f"  {sound} {name}_cover {name}_cover_ok",
        "",
    ])


def main():
    output = ["import FractionalDeficit.FiniteCoreCoverage", "", "namespace FractionalDeficit.FiniteCore",
              "", "set_option Elab.async false", "set_option maxHeartbeats 0",
              "set_option maxRecDepth 8192", ""]
    for n in (4, 5, 6):
        layouts = generate(n, output)
        emit_coverage(n, None, f"partition{n}", f"verifyPartition {n} layouts{n} normalizations{n}",
                      "partitionReject", f"partition_coverage layouts{n} normalizations{n}",
                      "PartitionObstruction", output)
        for i, (layout, color) in enumerate(layouts):
            emit_coverage(n, color, f"graph{n}_{i}", f"verifyGraph {n} {layout}",
                          f"countReject {layout}.partition", f"graph_coverage {layout}",
                          "CountObstruction", output)
    output.extend(["end FractionalDeficit.FiniteCore", ""])
    Path("FractionalDeficit/FiniteCoreData.lean").write_text("\n".join(output))


if __name__ == "__main__":
    main()
