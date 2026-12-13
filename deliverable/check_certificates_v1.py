#!/usr/bin/env python3
"""Standalone verification of all 36 strengthened Delsarte certificates, 180 mutation tests, and 3 Johnson tightenings."""
from copy import deepcopy
import csv
import json
from math import comb, perm
from pathlib import Path

assert __debug__, "Enable assertions"
D = Path(__file__).resolve().parent


def pair(z: dict, P: list[int], Q: list[int]) -> int:
    z = z.copy()
    v = 1
    for p in zip(P, Q, strict=True):
        v *= z[p]
        z[p] = max(z[p] - 1, 0)
    return v


def check(r: dict) -> int:
    n, d, w, M = r["n"], r["d"], r["w"], r["M"]
    assert 2 * w <= n and d % 2 == 0 and 0 < d <= 2 * w and r["lower"] < M <= r["old"]

    def value(t: int) -> int:
        z = {(1, 1): t, (1, 0): w - t, (0, 1): w - t, (0, 0): n - 2 * w + t}
        diag = {(1, 1): w, (1, 0): 0, (0, 1): 0, (0, 0): n - w}
        total = 0
        for kind, *args, c in r["terms"]:
            assert type(c) is int and c > 0
            if kind == "K":
                (j,) = args
                v = sum(
                    (-1) ** (j - i) * comb(j, i) * perm(t, i) * perm(n - 2 * w + t, i) * perm(w - t, j - i) ** 2
                    for i in range(j + 1)
                )
            else:
                assert kind == "R"
                a, b, h, p, s, q = args
                P = [1] * a + [0] * b
                terms = [(P + [1] * h, p), (P + [0] * h, s)]
                L = sum(i * pair(diag, A, A) for A, i in terms)
                G = sum(i * j * pair(z, A, B) for A, i in terms for B, j in terms)
                v = M * M * G - (2 * q + 1) * M * L + q * (q + 1) * perm(n, a + b + h)
                f = n - 2 * w + t
                N = comb(n, a) * comb(n - a, b) * comb(n - a - b, h)
                H = comb(w, a) * comb(n - w, b) * (p * comb(w - a, h) + s * comb(n - w - b, h))
                V = comb(t, a) * comb(f, b) * (
                    p * p * comb(max(t - a, 0), h) + s * s * comb(max(f - b, 0), h) + 2 * p * s * comb(w - t, h)
                )
                alt = perm(a, a) * perm(b, b) * perm(h, h) * (M * M * V - (2 * q + 1) * M * H + q * (q + 1) * N)
                assert v == alt
            total += c * v
        return total

    diag = value(w)
    cap = max(value(t) for t in range(w - d // 2 + 1))
    assert cap == r["cap"] and diag + (M - 1) * cap < 0
    return -diag - (M - 1) * cap


def main() -> None:
    data = json.loads((D / "certs_v2.json").read_text())
    assert len(data) == 36
    found: dict[tuple[int, int, int], int] = {}
    margins: dict[tuple[int, int, int], int] = {}
    rejected = 0
    for r in data:
        m = check(r)
        key = (r["n"], r["d"], r["w"])
        found[key] = r["M"] - 1
        found[(r["n"], r["d"], r["n"] - r["w"])] = r["M"] - 1
        margins[key] = m
        for k in range(5):
            v = deepcopy(r)
            if k == 0:
                v["cap"] -= 1
            elif k == 1:
                v["terms"][0][-1] *= -1
            elif k == 2:
                v["terms"] = []
            elif k == 3:
                v["M"] = r["old"] + 1
            elif k == 4:
                v["terms"][-1][-2] += 100000
            try:
                check(v)
            except AssertionError:
                rejected += 1
            else:
                raise ValueError(f"Mutation survived: {key} {k}")

    # Verify the 3 Johnson recursion tightenings
    assert (26 * found[(25, 6, 12)]) // 13 == 61120
    assert (30 * found[(29, 12, 11)]) // 12 == 490
    assert (32 * found[(31, 12, 10)]) // 11 == 564

    rows = list(csv.DictReader((D / "brouwer_updates_v1.csv").open()))
    assert len(rows) == 37
    total_gain = sum(int(row["gain"]) for row in rows)
    assert total_gain == 2057
    print(f"OK: 36 direct certificates + 3 Johnson tightenings = {len(rows)} rows, total_decrease={total_gain}, mutations_rejected={rejected}")


if __name__ == "__main__":
    main()
