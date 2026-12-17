#!/usr/bin/env python3
"""
Negative / mutation test suite (17 injected faults) for verify.py.
Confirms that VerificationError genuinely fires with the expected gate
message under `python3 -B -O` across all seven verification suites.
"""

from __future__ import annotations

import contextlib
import math
import sys

import verify


@contextlib.contextmanager
def monkeypatch_attr(obj, name: str, value):
    orig = getattr(obj, name)
    setattr(obj, name, value)
    try:
        yield
    finally:
        setattr(obj, name, orig)


def expect_fail(fn, label: str, expected_substr: str) -> None:
    try:
        fn()
    except verify.VerificationError as exc:
        msg = str(exc)
        if expected_substr not in msg:
            raise SystemExit(
                f"FAIL: wrong gate fired for {label}: "
                f"expected substring {expected_substr!r} in {msg!r}"
            )
        print(f"PASS (caught injected fault): {label} [{expected_substr}]")
        return
    raise SystemExit(f"FAIL: injected fault was NOT caught: {label}")


def main() -> int:
    # 1. check(False) must fire under -O
    expect_fail(
        lambda: verify.check(False, "deliberate failure"),
        "1. check(False) active under -O",
        "deliberate failure",
    )

    # 2. Corrupt K_eq -> breaks equilibrium kernel ordering
    with monkeypatch_attr(verify, "K_eq", lambda s: 2.0 * verify.K_sld(s)):
        expect_fail(
            verify.verify_equilibrium_ordering_and_frechet,
            "2. corrupted K_eq violates equilibrium ordering",
            "Equilibrium kernel ordering violated",
        )

    # 3. Corrupt K_eq_opt downward -> breaks upper ordering K_RLD < K_eq_opt
    with monkeypatch_attr(verify, "K_eq_opt", lambda s: 0.5 * verify.K_bkm(s)):
        expect_fail(
            verify.verify_equilibrium_ordering_and_frechet,
            "3. corrupted K_eq_opt breaks upper ordering",
            "Equilibrium kernel ordering violated",
        )

    # 4. Corrupt K_eq inside lattice Rindler spectral check
    with monkeypatch_attr(verify, "K_eq", lambda s: 1.5 * verify.K_bkm(s)):
        expect_fail(
            verify.verify_lattice_rindler_spectral,
            "4. corrupted K_eq inside verify_lattice_rindler_spectral()",
            "kernel ordering violated",
        )

    # 5. Corrupt K_P_integral upward -> triggers negative signed FD diff
    orig_kp = verify.K_P_integral
    with monkeypatch_attr(
        verify,
        "K_P_integral",
        lambda fn, s, xmin=0.0, xmax=math.inf: (1.0 + 1e-5) * orig_kp(fn, s, xmin, xmax),
    ):
        expect_fail(
            verify.verify_fiber_taylor_and_tracial_identity,
            "5. injected H_FD < H_theory caught by positivity invariant",
            "signed FD rel diff -",
        )

    # 6. Tighten symmetric_fd_upper_bound -> catches oversized positive FD error
    with monkeypatch_attr(verify, "symmetric_fd_upper_bound", lambda c, h: 1e-9):
        expect_fail(
            verify.verify_fiber_taylor_and_tracial_identity,
            "6. tightened symmetric_fd_upper_bound violation",
            "outside (0, 1.000e-09]",
        )

    # 7. Corrupt K_P_integral inside correlated 3x3 Hessian
    with monkeypatch_attr(
        verify,
        "K_P_integral",
        lambda fn, s, xmin=0.0, xmax=math.inf: 1.05 * orig_kp(fn, s, xmin, xmax),
    ):
        expect_fail(
            verify.verify_correlated_3x3_hessian_and_cloaking,
            "7. corrupted K_P_integral inside correlated 3x3 Hessian",
            "H_MM mismatch",
        )

    # 8. Corrupt K_P_opt_integral downward below K_bkm
    with monkeypatch_attr(
        verify,
        "K_P_opt_integral",
        lambda fn, s, xmin=0.0, xmax=math.inf: 0.9 * verify.K_bkm(s),
    ):
        expect_fail(
            verify.verify_optimal_recovery_and_bandwidth,
            "8. corrupted K_P_opt_integral below K_BKM",
            "K_P < K_BKM < K_opt violated",
        )

    # 9. Inflate c_omega -> violates harmonic-deficit identity inside CLPW suite
    orig_c = verify.c_omega
    with monkeypatch_attr(verify, "c_omega", lambda w: 10.0 * orig_c(w)):
        expect_fail(
            verify.verify_clpw_entropy_deficit_frontier,
            "9. inflated c_omega violates harmonic-deficit identity",
            "Harmonic deficit identity failed",
        )

    # 10. Deflate E_star_bound below E_max_exact -> caught by Lambert ceiling check
    orig_estar = verify.E_star_bound
    with monkeypatch_attr(verify, "E_star_bound", lambda d: 0.9 * orig_estar(d)):
        expect_fail(
            verify.verify_clpw_entropy_deficit_frontier,
            "10. deflated E_star_bound below E_max_exact rejected",
            "E_star < E_max",
        )

    # 11. Deflate binary_kl -> caught by near-dS Pinsker pinning gate
    orig_bkl = verify.binary_kl
    with monkeypatch_attr(verify, "binary_kl", lambda p, q: 0.01 * orig_bkl(p, q)):
        expect_fail(
            verify.verify_clpw_entropy_deficit_frontier,
            "11. deflated binary_kl violates near-dS Pinsker pinning",
            "Near-dS Pinsker pinning violated",
        )

    # 12. Inflate K_P_integral to K_BKM inside CLPW suite -> violates CLPW factorized frontier
    with monkeypatch_attr(
        verify,
        "K_P_integral",
        lambda fn, s, xmin=0.0, xmax=math.inf: verify.K_bkm(s),
    ):
        expect_fail(
            verify.verify_clpw_entropy_deficit_frontier,
            "12. zero-deficit clock violates CLPW factorized frontier",
            "CLPW factorized frontier violated",
        )

    # 13. Inflate phi_kl -> violates Pythagorean bound
    orig_phi = verify.phi_kl
    with monkeypatch_attr(verify, "phi_kl", lambda E: 1.5 * orig_phi(E)):
        expect_fail(
            verify.verify_clpw_entropy_deficit_frontier,
            "13. inflated phi_kl violates Pythagorean bound",
            "Pythagorean bound violated",
        )

    # 14. Corrupt K_bkm -> breaks non-dominated tanh & unitary excitation agreement
    orig_kbkm = verify.K_bkm
    with monkeypatch_attr(verify, "K_bkm", lambda s: 1.05 * orig_kbkm(s)):
        expect_fail(
            verify.verify_unbounded_tanh_and_unitary_sign,
            "14. corrupted K_bkm breaks tanh/unitary convergence",
            "One-sided tanh rel err too large",
        )

    # 15. Drop 1/Z normalization in block-triple model -> caught by state-normalization check
    with monkeypatch_attr(verify, "block_triple_partition_Z", lambda: 1.0):
        expect_fail(
            verify.verify_unbounded_tanh_and_unitary_sign,
            "15. unnormalized block-triple state (Z=1) rejected",
            "Block-triple state not normalized",
        )

    # 16. Corrupt R2_fs -> breaks Faulkner-Speranza kernel-level identity
    orig_r2 = verify.R2_fs
    with monkeypatch_attr(verify, "R2_fs", lambda x: 1.05 * orig_r2(x)):
        expect_fail(
            verify.verify_clpw_entropy_deficit_frontier,
            "16. corrupted R2_fs violates Faulkner-Speranza kernel identity",
            "Faulkner-Speranza kernel identity failed",
        )

    # 17. Corrupt K_P_opt_integral upward -> breaks sharp Airy-Gamma mixture leading constant check
    orig_kopt = verify.K_P_opt_integral
    with monkeypatch_attr(
        verify,
        "K_P_opt_integral",
        lambda fn, s, xmin=0.0, xmax=math.inf: (1.05 * orig_kopt(fn, s, xmin, xmax)) if s == 1.0 else orig_kopt(fn, s, xmin, xmax),
    ):
        expect_fail(
            verify.verify_clpw_entropy_deficit_frontier,
            "17. inflated K_P_opt_integral breaks Airy-Gamma sharp leading coeff",
            "Airy-Gamma mixture optimal-lifting leading coeff off",
        )

    mode = "-O" if sys.flags.optimize else "default"
    print(f"ALL 17 NEGATIVE TESTS PASSED (17/17 injected faults rejected under {mode} with expected gate substrings).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
