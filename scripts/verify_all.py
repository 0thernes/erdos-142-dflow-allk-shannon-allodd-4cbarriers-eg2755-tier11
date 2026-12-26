#!/usr/bin/env python3
"""Independent Zero-Float Exact Integer Oracle & Live Lean 4.36.0 Tamper Test.

AST-enforced zero floating-point literals, zero `float(...)` calls, and zero `ast.Div` (`/`)
anywhere in this oracle (100% exact integer / `//` / `%` arithmetic only).
"""
import argparse
import ast
import math
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent


def check_ast_zero_float() -> None:
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Forbidden float literal at line {node.lineno}: {node.value}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"Forbidden true-division (/) at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"Forbidden float() call at line {node.lineno}")


def check_static_lean_hygiene() -> None:
    lean_files = sorted(ROOT.glob("FrontierCrowns/**/*.lean")) + [
        ROOT.joinpath("FrontierCrowns.lean"),
        ROOT.joinpath("Solution.lean"),
        ROOT.joinpath("VerifyAxioms.lean"),
    ]
    forbidden = [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"\bnative_decide\b", "native_decide"),
        (r"\bdecide\s*\+\s*native\b", "decide +native"),
        (r"^\s*axiom\s+", "custom axiom"),
        (r"\bunsafe\b", "unsafe"),
        (r"@\[extern", "@[extern]"),
        (r"@\[implemented_by", "@[implemented_by]"),
    ]
    for path in lean_files:
        txt = path.read_text(encoding="utf-8")
        # Strip line comments and block comments conservatively
        clean = re.sub(r"/-.*?-/", "", txt, flags=re.S)
        clean = re.sub(r"--.*", "", clean)
        for pat, label in forbidden:
            if re.search(pat, clean, re.M):
                raise AssertionError(f"Forbidden `{label}` found in {path.relative_to(ROOT)}")


def verify_pillar1_dflow() -> None:
    # (3, 8)-safe word of period 9 and weight 4: 011000011
    w9 = [0, 1, 1, 0, 0, 0, 0, 1, 1]
    assert sum(w9) == 4 and len(w9) == 9
    for d in range(1, 9):
        for i in range(9):
            assert not (w9[i] == 1 and w9[(i + d) % 9] == 1 and w9[(i + 2 * d) % 9] == 1)
    # (4, 3)-safe word of period 12 and weight 8: 011100111011
    w12 = [0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1]
    assert sum(w12) == 8 and len(w12) == 12
    for d in range(1, 4):
        for i in range(12):
            assert not all(w12[(i + j * d) % 12] == 1 for j in range(4))
    # Adversarial control: 8-periodic 11010100 is NOT (3,4)-safe (contains 3-AP mod 8 at d=4? Wait: d=2 or d=3)
    w8 = [1, 1, 0, 1, 0, 1, 0, 0]
    hit = any(
        all(w8[(i + j * d) % 8] == 1 for j in range(3))
        for d in range(1, 5)
        for i in range(8)
    )
    assert hit, "Adversarial word8 must contain a 3-AP with step <= 4"


def verify_pillar2_shannon() -> None:
    # Exact O(1) shifted-Baumert 3 mod 4 lower bound vs Hales and Mustafa Ahmed
    def shannon_1mod4_M(q: int) -> int:
        return ((4 * q + 1) * q * (q * q + q // 4)) // 4

    def shannon_1mod4_c(q: int) -> list[int]:
        t = q // 4
        r = q % 4
        c2 = q * q + t
        c3 = q * c2 + 2 * t if r == 2 else (q * c2 + 3 * t + 1 if r == 3 else q * c2)
        return [1, q, c2, c3]

    def exact_hit_o1(n: int, M: int, c: int) -> int:
        g = math.gcd(c, M)
        return g * (((3 * M - 1) // (n * g) + 1) + (M // g - ((n - 1) * M + n * g - 1) // (n * g)))

    def shannon_3mod4_O1_lb(q: int) -> int:
        n = 4 * q + 1
        M = shannon_1mod4_M(q)
        cs = shannon_1mod4_c(q)
        hsum = sum(exact_hit_o1(n, M, c) for c in cs)
        return M * ((n + 4) ** 4) + hsum * ((n + 4) ** 3)

    ahmed_3mod4 = {
        31: 3024345589,
        35: 8039749278,
        39: 19701410570,
        43: 43079562226,
        47: 87920249936,
        51: 169335238766,
        55: 314094712693,
        59: 551045710214,
        63: 931981887136,
        67: 1526352023167,
        71: 2446229488636,
        75: 3793352926364,
        79: 5750492310226,
        83: 8540892486036,
    }
    for N in range(17, 201, 2):
        m = (N - 1) // 2
        hales_d8 = (m * m + m // 2) ** 4
        if N % 4 == 1:
            q = (N - 1) // 4
            val = shannon_1mod4_M(q) * (N ** 4)
            assert val > hales_d8, f"Failed 1 mod 4 at C_{N}"
        else:
            q = (N - 3) // 4
            val = shannon_3mod4_O1_lb(q)
            assert val > hales_d8, f"Failed 3 mod 4 at C_{N}"
            if N in ahmed_3mod4:
                assert val > ahmed_3mod4[N], f"Failed Ahmed beat at C_{N}"
    assert shannon_3mod4_O1_lb(33) >= 424400205554375


def verify_pillar3_4c() -> None:
    # Z_5^2 non-additive cap of size 6 > 2^2 = 4
    S5 = [(0, 0), (0, 1), (1, 0), (1, 1), (2, 3), (4, 3)]
    assert len(set(S5)) == 6
    for i, a in enumerate(S5):
        for j, b in enumerate(S5):
            for k, c in enumerate(S5):
                if i != j and j != k and i != k:
                    assert not ((a[0] + c[0]) % 5 == (2 * b[0]) % 5 and (a[1] + c[1]) % 5 == (2 * b[1]) % 5)
    # F_3^4 elliptic quadric cap of size 20 > 4^2 = 16
    S3 = [
        (x0, x1, x2, x3)
        for x0 in range(3)
        for x1 in range(3)
        for x2 in range(3)
        for x3 in range(3)
        if (x0, x1, x2, x3) != (0, 0, 0, 0) and (x0 * x0 + x1 * x1 + x2 * x2 + 2 * x3 * x3) % 3 == 0
    ]
    assert len(S3) == 20
    S3_set = set(S3)
    for i in range(len(S3)):
        for j in range(i + 1, len(S3)):
            a, b = S3[i], S3[j]
            c = tuple((-a[t] - b[t]) % 3 for t in range(4))
            assert c not in S3_set
    # Perron Collatz-Wielandt witness T = [[2,1],[1,1]], v = (1618, 1000)
    assert 2 * 1618 + 1000 >= (2618 * 1618) // 1000
    assert 1000 * (2 * 1618 + 1000) >= 2618 * 1618
    assert 1000 * (1618 + 1000) >= 2618 * 1000


def verify_pillar4_eg_and_paley() -> None:
    # Exact Ellenberg-Gijswijt Chernoff constant check
    p, q = 59307, 100000
    assert (q * q + p * q + p * p) ** 3 * (100000000 ** 3) <= (p * p * q ** 4) * (275510462 ** 3)
    assert (59 * 59 + 35 * 59 + 35 * 35) ** 3 * (10000000 ** 3) <= (35 * 35 * 59 ** 4) * (27551047 ** 3)
    # Independent verification of all 5 new Paley 11-clique witnesses (P_733..P_773)
    witnesses = {
        733: [0, 1, 724, 707, 697, 693, 536, 656, 509, 495, 148],
        757: [0, 1, 747, 748, 658, 572, 412, 588, 511, 539, 176],
        761: [0, 1, 745, 743, 741, 724, 722, 703, 720, 149, 144],
        769: [0, 1, 761, 752, 760, 751, 376, 720, 675, 599, 579],
        773: [0, 1, 749, 763, 628, 604, 614, 390, 214, 69, 58],
    }
    for prime, wit in witnesses.items():
        assert prime % 4 == 1
        assert all(prime % d != 0 for d in range(2, math.isqrt(prime) + 1))
        assert len(wit) == 11 and len(set(wit)) == 11
        qrs = {(x * x) % prime for x in range(1, prime)}
        for a in wit:
            assert 0 <= a < prime
            for b in wit:
                if a != b:
                    assert (a - b) % prime in qrs
    # Exact 4b q215 cleared-integer wall
    assert 7580758318 < 7580765973 < 9999870000
    assert 7580765973 - 7580758318 == 7655


def verify_pillar5_tier11() -> None:
    # Stage 1..5 log2 powering certs
    assert 11 ** 189 <= (1 << 26) * (10 ** 189)
    assert 11700 ** 153 <= (1 << 115) * (6949 ** 153)
    assert 4 <= (1 << 2)
    assert 25 ** 205 <= (1 << 952)
    assert 49207500 ** 118 <= (1 << 1451) * (9781 ** 118)
    # Tier-11 exact classical Rankin C_Rankin(11) = 352 and our bounds
    classic11 = (11 ** 11) * (2 ** 10) * (2 ** 45)
    assert classic11 == 352 ** 11
    assert (330503 ** 11) * 2 < classic11 * (1000 ** 11)
    num5 = 26 * 115 * 2 * 952 * 1451
    den5 = 189 * 153 * 1 * 205 * 118
    pref11 = (11 ** 11) * (2 ** 10)
    assert pref11 * num5 * (2 ** 35) * (1000 ** 11) < (234614 ** 11) * den5
    assert pref11 * num5 * (2 ** 34) * (1000 ** 11) < (220286 ** 11) * den5
    assert 234614 * 10000 < 352000 * 6666
    assert 220286 * 10000 < 330503 * 6666


def run_live_lean_tamper_test() -> None:
    bad_lean = (
        "import FrontierCrowns\n"
        "theorem deliberately_false_tamper : (234614 : Nat) < 220286 := by decide\n"
    )
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as fh:
        fh.write(bad_lean)
        tmp_path = pathlib.Path(fh.name)
    try:
        res = subprocess.run(
            ["lake", "env", "lean", str(tmp_path)],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode == 0:
            raise AssertionError("CRITICAL: Active Lean 4.36.0 kernel ACCEPTED a deliberately false theorem!")
    finally:
        tmp_path.unlink(missing_ok=True)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--tamper-test", action="store_true", help="Run live Lean 4.36.0 rejection test")
    args = parser.parse_args()
    check_ast_zero_float()
    check_static_lean_hygiene()
    verify_pillar1_dflow()
    verify_pillar2_shannon()
    verify_pillar3_4c()
    verify_pillar4_eg_and_paley()
    verify_pillar5_tier11()
    if args.tamper_test:
        run_live_lean_tamper_test()
    print("ALL INDEPENDENT ZERO-FLOAT ORACLE CHECKS PASSED" + (" (INCLUDING LIVE LEAN TAMPER TEST)" if args.tamper_test else "") + ".")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
