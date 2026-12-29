#!/usr/bin/env python3
"""Numerical companion to the Lean library `CertifiedEigenvalues`.

    python3 computational/verify_numerics.py            run all checks
    python3 computational/verify_numerics.py --propose  recompute the certificate from numpy

The checks fall into three groups.

* exact:  `certificate.json` is validated in rational arithmetic (`fractions.Fraction`), using the
          same conditions as `EigenCertificate.IsValid` in Lean, and compared with the literals in
          `CertifiedEigenvalues/Mathieu.lean`.
* independent: the enclosures are compared with roots of the characteristic polynomial, isolated by
          exact sign changes, and with 50-digit eigenvalues from mpmath.
* illustrative: random tests of the general theorems in floating point, with a fixed seed. These
          are sanity checks of the statements, not evidence of the kind Lean provides.
"""

from __future__ import annotations

import json
import re
import sys
from fractions import Fraction
from math import ceil, floor
from pathlib import Path

import mpmath
import numpy as np
import sympy
from scipy.special import mathieu_b

HERE = Path(__file__).resolve().parent
CERTIFICATE = HERE / "certificate.json"
LEAN_FILE = HERE.parent / "CertifiedEigenvalues" / "Mathieu.lean"
SEED = 20260101


# Exact rational arithmetic ---------------------------------------------------------------------

def dot(u, v):
    return sum((a * b for a, b in zip(u, v, strict=True)), Fraction(0))


def mat_vec(a, v):
    return [dot(row, v) for row in a]


def rat_rayleigh(a, v):
    """`ratRayleigh` in Lean."""
    return dot(mat_vec(a, v), v) / dot(v, v)


def rat_residual(a, v):
    """`ratResidual` in Lean."""
    rho = rat_rayleigh(a, v)
    return [y - rho * x for y, x in zip(mat_vec(a, v), v, strict=True)]


def load_certificate(path=CERTIFICATE):
    raw = json.loads(path.read_text())
    cert = {key: [Fraction(*pair) for pair in raw[key]]
            for key in ("radius", "gap", "lower", "upper")}
    cert["matrix"] = [[Fraction(x) for x in row] for row in raw["matrix"]]
    cert["vec"] = [[Fraction(x) for x in row] for row in raw["vec"]]
    return cert


def validity_conditions(cert):
    """The fields of `EigenCertificate.IsValid`, evaluated exactly."""
    a, vec, eps, gap = cert["matrix"], cert["vec"], cert["radius"], cert["gap"]
    idx = range(len(a))
    rho = [rat_rayleigh(a, v) for v in vec]
    res = [rat_residual(a, v) for v in vec]
    err = [eps[i] ** 2 / gap[i] for i in idx]
    return {
        "isSymm": all(a[i][j] == a[j][i] for i in idx for j in idx),
        "vec_pos": all(dot(v, v) > 0 for v in vec),
        "radius_nonneg": all(e >= 0 for e in eps),
        "radius_lt_gap": all(eps[i] < gap[i] for i in idx),
        "residual_le": all(dot(res[i], res[i]) <= eps[i] ** 2 * dot(vec[i], vec[i]) for i in idx),
        "gap_le": all(gap[i] + eps[j] <= abs(rho[i] - rho[j]) for i in idx for j in idx if i != j),
        "lower_le": all(cert["lower"][i] <= rho[i] - err[i] for i in idx),
        "le_upper": all(rho[i] + err[i] <= cert["upper"][i] for i in idx),
    }


def propose_certificate(matrix, vec_scale=10**6, eps_den=10**7, gap_den=10, out_den=10**11):
    """Round floating-point eigenvectors to integers and derive rational bounds exactly.

    numpy is used only to guess the vectors; everything after the rounding is exact."""
    a = [[Fraction(x) for x in row] for row in matrix]
    _, q = np.linalg.eigh(np.array(matrix, dtype=float))
    idx = range(len(a))
    vec = []
    for k in idx:
        col = q[:, k] / q[np.argmax(np.abs(q[:, k])), k]
        vec.append([Fraction(round(vec_scale * float(t))) for t in col])
    rho = [rat_rayleigh(a, v) for v in vec]
    eps = []
    for v in vec:
        r = rat_residual(a, v)
        target = dot(r, r) / dot(v, v)
        k = floor(eps_den * float(target) ** 0.5)
        while Fraction(k, eps_den) ** 2 < target:
            k += 1
        eps.append((k, eps_den))
    gap = []
    for i in idx:
        g = min(abs(rho[i] - rho[j]) - Fraction(*eps[j]) for j in idx if j != i)
        gap.append((floor(gap_den * g), gap_den))
    err = [Fraction(*eps[i]) ** 2 / Fraction(*gap[i]) for i in idx]
    return {
        "matrix": [list(row) for row in matrix],
        "vec": [[int(x) for x in v] for v in vec],
        "radius": [list(e) for e in eps],
        "gap": [list(g) for g in gap],
        "lower": [[floor(out_den * (rho[i] - err[i])), out_den] for i in idx],
        "upper": [[ceil(out_den * (rho[i] + err[i])), out_den] for i in idx],
    }


# The Lean source ---------------------------------------------------------------------------------

def parse_rational(text):
    """Parse `a`, `a / b` or `a / 10 ^ k`."""
    num, _, den = (part.strip() for part in text.partition("/"))
    if not den:
        return Fraction(int(num))
    base, _, exponent = (part.strip() for part in den.partition("^"))
    return Fraction(int(num), int(base) ** int(exponent or 1))


def parse_lean_certificate(path=LEAN_FILE):
    """Read the literals of `mathieuMatrix` and `mathieuCertificate` from the Lean source."""
    src = path.read_text()
    body = re.search(r"def mathieuMatrix.*?!!\[(.*?)\]", src, re.S).group(1)
    out = {"matrix": [[parse_rational(x) for x in row.split(",")] for row in body.split(";")]}
    block = re.search(r"def mathieuCertificate.*?where(.*?)\n\n", src, re.S).group(1)
    vec = re.search(r"vec := !\[(.*?\])\]", block, re.S).group(1)
    out["vec"] = [[parse_rational(x) for x in row.split(",")]
                  for row in re.findall(r"!\[(.*?)\]", vec, re.S)]
    for key in ("radius", "gap", "lower", "upper"):
        entries = re.search(rf"{key} := !\[(.*?)\]", block, re.S).group(1)
        out[key] = [parse_rational(x) for x in entries.split(",")]
    return out


# Checks ------------------------------------------------------------------------------------------

def check_certificate_valid():
    conditions = validity_conditions(load_certificate())
    return all(conditions.values()), f"{sum(conditions.values())}/{len(conditions)} conditions hold"


def check_lean_and_json_agree():
    lean, cert = parse_lean_certificate(), load_certificate()
    return lean == cert, "Mathieu.lean and certificate.json contain the same rationals"


def check_perturbed_certificates_rejected():
    """The conditions are not vacuous: small changes to the data make a condition fail."""
    broken = 0
    for key, factor in (("radius", Fraction(1, 2)), ("gap", Fraction(2)),
                        ("lower", 1 + Fraction(1, 10**9)), ("upper", 1 - Fraction(1, 10**9))):
        cert = load_certificate()
        cert[key][0] *= factor
        broken += not all(validity_conditions(cert).values())
    return broken == 4, f"{broken}/4 perturbed certificates rejected"


def check_characteristic_polynomial():
    """Each enclosure contains a sign change of the exact characteristic polynomial."""
    cert = load_certificate()
    t = sympy.symbols("t")
    to_sympy = lambda q: sympy.Rational(q.numerator, q.denominator)
    m = sympy.Matrix([[to_sympy(x) for x in row] for row in cert["matrix"]])
    p = sympy.Poly(m.charpoly(t).as_expr(), t)
    changes = sum(bool(p.eval(to_sympy(lo)) * p.eval(to_sympy(hi)) < 0)
                  for lo, hi in zip(cert["lower"], cert["upper"], strict=True))
    return changes == p.degree(), f"{changes} sign changes, degree {p.degree()}"


def check_high_precision_eigenvalues():
    cert = load_certificate()
    with mpmath.workdps(50):
        m = mpmath.matrix([[mpmath.mpf(x.numerator) / x.denominator for x in row]
                           for row in cert["matrix"]])
        eigs = sorted(mpmath.eigsy(m, eigvals_only=True))
        as_mpf = lambda q: mpmath.mpf(q.numerator) / q.denominator
        ok = all(as_mpf(lo) <= e <= as_mpf(hi)
                 for lo, e, hi in zip(cert["lower"], eigs, cert["upper"], strict=True))
    width = max(float(hi - lo) for lo, hi in zip(cert["lower"], cert["upper"], strict=True))
    return ok, f"4 eigenvalues inside, widest interval {width:.1e}"


def check_mathieu_characteristic_value():
    """b_2(1) lies just below the smallest truncated eigenvalue, as Rayleigh-Ritz predicts."""
    b2 = float(mathieu_b(2, 1.0))
    gap = float(load_certificate()["upper"][0]) - b2
    return 0 < gap < 1e-10, f"scipy b_2(1) = {b2:.12f}, upper bound - b_2(1) = {gap:.1e}"


def random_symmetric(rng, n, complex_entries):
    m = rng.standard_normal((n, n))
    if complex_entries:
        m = m + 1j * rng.standard_normal((n, n))
    return (m + m.conj().T) / 2


def check_random_bounds(trials=500):
    """Residual bound, Kato-Temple and eigenvector bound on random Hermitian matrices."""
    rng = np.random.default_rng(SEED)
    tol, worst_kt, worst_vec, used = 1e-10, 0.0, 0.0, 0
    ok = True
    for k in range(trials):
        n = int(rng.integers(2, 9))
        a = random_symmetric(rng, n, bool(k % 2))
        w, q = np.linalg.eigh(a)
        i = int(rng.integers(n))
        x = q[:, i] + 10.0 ** rng.uniform(-4, 0) * rng.standard_normal(n)
        x = x / np.linalg.norm(x)
        rho = float(np.vdot(x, a @ x).real)
        r = float(np.linalg.norm(a @ x - rho * x))
        near = int(np.argmin(np.abs(w - rho)))
        dist = np.abs(w - rho)
        ok &= dist[near] <= r + tol
        delta = float(np.min(np.delete(dist, near)))
        if dist[near] < delta:
            used += 1
            ratio = dist[near] * delta / r**2
            sin_theta = float(np.linalg.norm(x - q[:, near] * np.vdot(q[:, near], x)))
            worst_kt = max(worst_kt, ratio)
            worst_vec = max(worst_vec, sin_theta * delta / r)
            ok &= dist[near] <= r**2 / delta + tol and sin_theta <= r / delta + tol
    return bool(ok), (f"{used} matrices, largest error/bound: "
                      f"eigenvalue {worst_kt:.3f}, eigenvector {worst_vec:.3f}")


def check_temple_sharp():
    """Equality in Temple's inequality on span(u, v), checked exactly for diag(alpha, beta)."""
    count = 0
    for alpha, beta in ((0, 1), (-3, 5), (Fraction(1, 3), Fraction(7, 2))):
        a = [[Fraction(alpha), Fraction(0)], [Fraction(0), Fraction(beta)]]
        for s, t in ((1, 1), (3, -2), (1, 1000)):
            x = [Fraction(s), Fraction(t)]
            rho, r = rat_rayleigh(a, x), rat_residual(a, x)
            count += (beta - rho) * (rho - alpha) * dot(x, x) == dot(r, r)
    return count == 9, f"{count}/9 exact equalities"


def check_quadratic_convergence():
    """Halving the eigenvector error divides the Rayleigh quotient error by about four."""
    a = np.array(json.loads(CERTIFICATE.read_text())["matrix"], dtype=float)
    w, q = np.linalg.eigh(a)
    steps = 2.0 ** -np.arange(3, 11)
    errors = []
    for h in steps:
        x = q[:, 0] + h * q[:, 1]
        errors.append(x @ a @ x / (x @ x) - w[0])
    slope = float(np.polyfit(np.log(steps), np.log(errors), 1)[0])
    return abs(slope - 2) < 0.02, f"observed order {slope:.3f}"


def check_multiple_eigenvalue_needs_eigenspace():
    """For a double eigenvalue, the angle to one chosen eigenvector is not controlled."""
    a = np.diag([0.0, 0.0, 1.0])
    x, u = np.eye(3)[0], np.eye(3)[1]
    residual = np.linalg.norm(a @ x - (x @ a @ x) * x)
    sin_to_u = np.sqrt(1 - (x @ u) ** 2)
    sin_to_eigenspace = np.linalg.norm(x - np.diag([1.0, 1.0, 0.0]) @ x)
    ok = residual == 0 and sin_to_u == 1 and sin_to_eigenspace == 0
    return bool(ok), "residual 0, sin(x, u) = 1, sin(x, eigenspace) = 0"


CHECKS = (
    check_certificate_valid,
    check_lean_and_json_agree,
    check_perturbed_certificates_rejected,
    check_characteristic_polynomial,
    check_high_precision_eigenvalues,
    check_mathieu_characteristic_value,
    check_random_bounds,
    check_temple_sharp,
    check_quadratic_convergence,
    check_multiple_eigenvalue_needs_eigenspace,
)


def main(argv):
    if argv == ["--propose"]:
        matrix = json.loads(CERTIFICATE.read_text())["matrix"]
        print(json.dumps(propose_certificate(matrix)))
        return 0
    if argv:
        print(__doc__)
        return 2
    failures = 0
    for check in CHECKS:
        ok, detail = check()
        failures += not ok
        print(f"[{'PASS' if ok else 'FAIL'}] {check.__name__.removeprefix('check_')}: {detail}")
    print(f"{len(CHECKS) - failures} passed, {failures} failed")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
