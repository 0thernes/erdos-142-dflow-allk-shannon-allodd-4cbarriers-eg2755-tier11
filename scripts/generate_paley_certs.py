#!/usr/bin/env python3
"""Deterministic generator for zero-Mathlib balanced-CUT S3-orbit Paley-Sarkozy certificates (P_733..P_773)."""
import pathlib
import time

OUT_DIR = pathlib.Path(__file__).resolve().parent.parent / "FrontierCrowns"


def emit_prime(p: int, k_max: int = 11) -> None:
    t0 = time.time()
    qrs = set((x * x) % p for x in range(1, p))
    qr_bits = sum(1 << r for r in qrs)
    g = next(x for x in range(2, p) if x not in qrs)
    inv = [0] + [pow(r, p - 2, p) for r in range(1, p)]
    inv_bits = sum(inv[r] << (10 * r) for r in range(1, p))
    cand = [x for x in range(p) if x != 0 and x != 1 and x in qrs and (x - 1) % p in qrs]

    def orb_min_fn(c: int) -> int:
        return min(
            c,
            (p + 1 - c) % p,
            inv[c],
            inv[(p + 1 - c) % p],
            ((c + p - 1) * inv[c]) % p,
            (c * inv[(c + p - 1) % p]) % p,
        )

    orb_min = {c: orb_min_fn(c) for c in cand}
    reps = [c for c in cand if orb_min[c] == c]

    m_all = len(cand)
    adj_all = [0] * m_all
    for i in range(m_all):
        for j in range(i + 1, m_all):
            if (cand[j] - cand[i]) % p in qrs:
                adj_all[i] |= 1 << j
                adj_all[j] |= 1 << i
    best_clq: list[int] = []

    def find_clq(mask: int, cur: list[int]) -> None:
        nonlocal best_clq
        if len(best_clq) >= k_max - 2:
            return
        if mask == 0:
            if len(cur) > len(best_clq):
                best_clq = list(cur)
            return
        if len(cur) + mask.bit_count() <= len(best_clq):
            return
        rem = mask
        verts: list[int] = []
        cols: list[int] = []
        col = 0
        while rem:
            col += 1
            avail = rem
            while avail:
                lsb = avail & -avail
                v = lsb.bit_length() - 1
                verts.append(v)
                cols.append(col)
                rem ^= lsb
                avail &= ~(adj_all[v] | lsb)
        for idx in range(len(verts) - 1, -1, -1):
            if len(best_clq) >= k_max - 2:
                return
            if len(cur) + cols[idx] <= len(best_clq):
                return
            v = verts[idx]
            mask ^= 1 << v
            cur.append(v)
            find_clq(mask & adj_all[v], cur)
            cur.pop()

    find_clq((1 << m_all) - 1, [])
    Wclq = [0, 1] + [cand[i] for i in best_clq]
    assert len(Wclq) == k_max

    helper_defs: list[str] = []
    helper_idx = 0

    def tree_to_lean(t: tuple, depth: int = 0) -> str:
        nonlocal helper_idx
        if t[0] == "E":
            return "empty"
        if t[0] == "C":
            cs = ", ".join("[" + ", ".join(str(v) for v in cls) + "]" for cls in t[1])
            return f"col [{cs}]"
        if t[0] == "B":
            if depth >= 8:
                s_in = tree_to_lean(t[2], 0)
                s_out = tree_to_lean(t[3], 0)
                name = f"n_{helper_idx}"
                helper_idx += 1
                helper_defs.append(f"private def {name} : FastCliqueTree := br {t[1]} ({s_in}) ({s_out})")
                return name
            return f"br {t[1]} ({tree_to_lean(t[2], depth + 1)}) ({tree_to_lean(t[3], depth + 1)})"
        if depth >= 8:
            s_l = tree_to_lean(t[2], 0)
            s_r = tree_to_lean(t[3], 0)
            name = f"n_{helper_idx}"
            helper_idx += 1
            helper_defs.append(f"private def {name} : FastCliqueTree := cut {hex(t[1])} ({s_l}) ({s_r})")
            return name
        return f"cut {hex(t[1])} ({tree_to_lean(t[2], depth + 1)}) ({tree_to_lean(t[3], depth + 1)})"

    cert_entries: list[tuple[int, str]] = []
    for c in reps:
        sub = [d for d in cand if d != c and (d + p - c) % p in qrs and c <= orb_min[d]]
        m = len(sub)
        adj = [0] * m
        for i in range(m):
            for j in range(i + 1, m):
                if (sub[j] - sub[i]) % p in qrs:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i

        def greedy_color(mask: int) -> list[list[int]]:
            classes: list[list[int]] = []
            rem = mask
            while rem:
                cls: list[int] = []
                avail = rem
                while avail:
                    lsb = avail & -avail
                    v = lsb.bit_length() - 1
                    cls.append(v)
                    rem ^= lsb
                    avail &= ~(adj[v] | lsb)
                classes.append(cls)
            return classes

        def build_balanced(branches: list[tuple[int, tuple]]) -> tuple:
            if len(branches) == 1:
                v, tIn = branches[0]
                return ("B", v, tIn, ("E",))
            mid = len(branches) // 2
            left = branches[:mid]
            right = branches[mid:]
            left_mask = 0
            for v, _ in left:
                left_mask |= 1 << v
            return ("CUT", left_mask, build_balanced(left), build_balanced(right))

        def solve(mask: int, k: int) -> tuple:
            if mask == 0:
                return ("C", [])
            cur = mask
            branches: list[tuple[int, tuple]] = []
            while True:
                if cur == 0:
                    base_leaf: tuple = ("C", [])
                    break
                classes = greedy_color(cur)
                if len(classes) < k:
                    base_leaf = ("C", classes)
                    break
                v = classes[-1][0]
                tIn = solve(cur & adj[v], k - 1)
                branches.append((v, tIn))
                cur &= ~(1 << v)
            if not branches:
                return base_leaf
            if len(branches) <= 3:
                t = base_leaf
                for v, tIn in reversed(branches):
                    t = ("B", v, tIn, t)
                return t
            br_mask = 0
            for v, _ in branches:
                br_mask |= 1 << v
            return ("CUT", br_mask, build_balanced(branches), base_leaf)

        cert_entries.append((c, tree_to_lean(solve((1 << m) - 1, k_max - 2), 0)))

    wit_s = ", ".join(str(x) for x in Wclq)
    cand_s = ", ".join(str(x) for x in cand)
    reps_s = ", ".join(str(c) for c in reps)
    lines = [
        "-- SPDX-License-Identifier: Apache-2.0",
        "-- Copyright (c) 2026 Alexander Stephen Donahue",
        "-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)",
        "-- ORCID: 0009-0006-8168-9648",
        "",
        "import FrontierCrowns.PaleyCertCore",
        "",
        "set_option maxRecDepth 1024",
        "",
        f"namespace FrontierCrowns.PaleyP{p}",
        "open FrontierCrowns.PaleyCertCore",
        "open FastCliqueTree",
        "",
        f"def inv{p} : Nat := {hex(inv_bits)}",
        f"def qr{p} : Nat := {hex(qr_bits)}",
        f"def cand{p} : List Nat := [{cand_s}]",
        f"def wit{p} : List Nat := [{wit_s}]",
        "",
    ]
    lines.extend(helper_defs)
    lines.append("")
    for c, tstr in cert_entries:
        lines.append(f"private def t_{c} : FastCliqueTree := {tstr}")
    lines.append("")
    lines.append(f"private theorem ok_qr : qr{p} = qrBitsFast {p} := by decide")
    lines.append(f"private theorem ok_cand : cand{p} = candListFast {p} qr{p} := by decide")
    lines.append(f"private theorem ok_pre : checkPaleyPrefixFast {p} {g} {k_max} inv{p} qr{p} wit{p} = true := by decide")
    lines.append(f"private theorem ok_reps : cand{p}.filter (fun c => orbMinBits {p} inv{p} c == c) = [{reps_s}] := by decide")
    for c, _ in cert_entries:
        lines.append(f"private theorem ok_{c} : checkPaleyOrbitFast {p} {k_max} inv{p} qr{p} cand{p} {c} t_{c} = true := by decide")
    lines.append("")
    lines.append(f"/-- Exact Paley-Sarkozy closure `omega(P_{p}) = alpha(P_{p}) = {k_max}` (pure kernel, 0 `native_decide`). -/")
    lines.append(f"theorem paley_p{p}_exact :")
    lines.append(f"    ((IsPaleyClique {p} wit{p} ∧ wit{p}.length = {k_max}) ∧ (∀ K : List Nat, IsPaleyClique {p} K → K.length ≤ {k_max})) ∧")
    lines.append(f"    ((∃ W : List Nat, IsSqDiffFree {p} W ∧ W.length = {k_max}) ∧ (∀ A : List Nat, IsSqDiffFree {p} A → A.length ≤ {k_max})) := by")
    lines.append(f"  refine exact_paley_of_s3_fast ok_qr ok_cand ok_pre (fun c hc => ?_)")
    lines.append(f"  rw [ok_reps] at hc")
    lines.append(f"  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc")
    pats = " | ".join(["rfl"] * len(reps))
    lines.append(f"  rcases hc with {pats}")
    for c in reps:
        lines.append(f"  · exact ⟨t_{c}, ok_{c}⟩")
    lines.append("")
    lines.append(f"end FrontierCrowns.PaleyP{p}")
    path = OUT_DIR / f"PaleyP{p}.lean"
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote {path.name}: {path.stat().st_size:,d} B, g={g}, reps={len(reps)}, time={time.time()-t0:.2f}s")


if __name__ == "__main__":
    for prime in [733, 757, 761, 769, 773]:
        emit_prime(prime, 11)
