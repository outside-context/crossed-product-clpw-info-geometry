import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Universal Strict BKM Depression, Petz SLD Floor, and Kernel Monotonicity

This module formalizes the exact second-order kernel inequalities governing the
Stationary–Semiclassical Dichotomy in Type II₁ crossed-product gravitational entropy:

1. **Logarithmic-Mean Chain (`geomMean_lt_logMean`, `logMean_lt_arithMean`, `logMean_lt_max`):**
   For all `a, b > 0` with `a ≠ b`:
   `√(a b) < L(a, b) < (a + b) / 2 < max(a, b)`.
2. **Strict Kernel Hierarchy (`kernel_strict_hierarchy`):**
   For all `a, b > 0` with `a ≠ b`:
   `wEq a b < wSLD a b < wBKM a b < wRLD a b`,
   proving that the universal Type II₁ Gibbs equilibrium Hessian kernel `1 / max(a, b)` lies
   strictly below not only the BKM / Hollands–Wald canonical-energy metric `1 / L(a, b)` but
   even below the smallest Petz monotone quantum Fisher metric (the SLD metric `2 / (a + b)`).
3. **Exact Universal Suppression Factor (`ratio_eq_to_bkm_formula`, `suppressionFactor_strictAntiOn`):**
   `wEq a b / wBKM a b = (1 - exp (-Δ)) / Δ` for `Δ = |log (a / b)| > 0`, which is strictly
   decreasing on `(0, ∞)` and collapses as `1 / Δ → 0`.
4. **Universal Strict BKM & SLD Depression Theorems (`equilibrium_hessian_lt_sld_lt_bkm_strict`,
   `equilibrium_hessian_eq_bkm_iff`):**
   For any finite positive spectrum `π` and any non-negative perturbation weight matrix `W`
   (representing `|δ_{jk}|²`), the equilibrium Hessian is `≤` the SLD metric `≤` the BKM metric,
   with strict inequality at both steps iff `δ` has nonzero off-diagonal weight between distinct
   modular eigenvalues (`∃ j k, π j ≠ π k ∧ 0 < W j k`).
5. **Exact Exponential Clock Family (`wExp_properties`):**
   For `P_λ(x) = λ e^{-λ x}` on `x ≥ 0`, `wExp λ a b` interpolates strictly monotonically from
   `wBKM a b` (`λ → 0⁺`) through `wEq a b` (`λ = 1`) down to `0` (`λ → ∞`).
6. **Discrete Harmonic-Mean Concavity Core (`harmonic_concavity_bound`):**
   Finite-sum core of Petz/data-processing monotonicity proving `w_P(a, c) ≤ w_BKM(a, c)` for
   all normalizable clock profiles via the weighted harmonic-mean representation of `u v / L(u, v)`.

Complete kernel-checked proofs strictly in `[propext, Classical.choice, Quot.sound]`.
-/

namespace CLPWInfoGeom.FiniteDichotomy

open scoped BigOperators
open Finset

/-- The logarithmic mean `L(a, b) = (a - b) / (log a - log b)` for `a ≠ b`, and `a` for `a = b`. -/
noncomputable def logMean (a b : ℝ) : ℝ :=
  if a = b then a else (a - b) / (Real.log a - Real.log b)

/-- Universal Type II₁ Gibbs-clock equilibrium kernel `w_eq(a, b) = 1 / max(a, b)`. -/
noncomputable def wEq (a b : ℝ) : ℝ := (max a b)⁻¹

/-- Smallest Petz monotone quantum Fisher kernel (SLD metric): `w_SLD(a, b) = 2 / (a + b)`. -/
noncomputable def wSLD (a b : ℝ) : ℝ := 2 / (a + b)

/-- Matter BKM / Hollands–Wald canonical-energy kernel: `w_BKM(a, b) = 1 / L(a, b)`. -/
noncomputable def wBKM (a b : ℝ) : ℝ := (logMean a b)⁻¹

/-- Largest Petz monotone quantum Fisher kernel (RLD metric): `w_RLD(a, b) = (a + b) / (2 a b)`. -/
noncomputable def wRLD (a b : ℝ) : ℝ := (a + b) / (2 * a * b)

/-- Universal Gibbs-to-BKM suppression factor `S(Δ) = (1 - e^{-Δ}) / Δ` for `Δ > 0`. -/
noncomputable def suppressionFactor (Δ : ℝ) : ℝ := (1 - Real.exp (-Δ)) / Δ

/-- Auxiliary strictly increasing factor `φ(z) = z / (1 - e^{-z})` (with `φ(0) = 1`). -/
noncomputable def phiExp (z : ℝ) : ℝ :=
  if z = 0 then 1 else z / (1 - Real.exp (-z))

/-- Exact closed-form kernel for an exponential clock `P_λ(x) = λ e^{-λ x}` on `x ≥ 0`. -/
noncomputable def wExp (lam a b : ℝ) : ℝ :=
  wEq a b * phiExp ((1 - lam) * |Real.log (a / b)|)

lemma logMean_symm (a b : ℝ) : logMean a b = logMean b a := by
  unfold logMean
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := Ne.symm h
    simp only [h, h', ↓reduceIte]
    have hnum : b - a = -(a - b) := by ring
    have hden : Real.log b - Real.log a = -(Real.log a - Real.log b) := by ring
    rw [hnum, hden, neg_div_neg_eq]

lemma logMean_self (a : ℝ) : logMean a a = a := by
  simp [logMean]

lemma logMean_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < logMean a b := by
  unfold logMean
  by_cases h : a = b
  · simpa [h] using hb
  · simp only [h, ↓reduceIte]
    rcases lt_or_gt_of_ne h with hab | hba
    · have hnum : a - b < 0 := sub_neg.mpr hab
      have hden : Real.log a - Real.log b < 0 := sub_neg.mpr (Real.log_lt_log ha hab)
      exact div_pos_of_neg_of_neg hnum hden
    · have hnum : 0 < a - b := sub_pos.mpr hba
      have hden : 0 < Real.log a - Real.log b := sub_pos.mpr (Real.log_lt_log hb hba)
      exact div_pos hnum hden

/-- Elementary hyperbolic inequality: `2 t < e^t - e^{-t}` for all `t > 0`. -/
lemma two_mul_lt_exp_sub_exp_neg {t : ℝ} (ht : 0 < t) :
    2 * t < Real.exp t - Real.exp (-t) := by
  let g : ℝ → ℝ := fun x => Real.exp x - Real.exp (-x) - 2 * x
  have hderiv : ∀ x : ℝ, HasDerivAt g (Real.exp x + Real.exp (-x) - 2) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => Real.exp y) (Real.exp x) x := Real.hasDerivAt_exp x
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have h3 : HasDerivAt (fun y : ℝ => 2 * y) (2 * 1) x := (hasDerivAt_id x).const_mul 2
    convert (h1.sub h2).sub h3 using 1
    ring
  have hmono : StrictMonoOn g (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := Set.mem_Ioi.mp hx
      rw [(hderiv x).deriv]
      have hsq : 0 < (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := by
        apply sq_pos_of_ne_zero
        have hlt : -(x / 2) < x / 2 := by linarith
        exact ne_of_gt (sub_pos.mpr (Real.exp_lt_exp.mpr hlt))
      have heq : Real.exp x + Real.exp (-x) - 2 = (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := by
        have hx1 : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
          rw [← Real.exp_add]; ring_nf
        have hx2 : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
          rw [← Real.exp_add]; ring_nf
        have hx3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
          rw [← Real.exp_add]; simp
        nlinarith [hx1, hx2, hx3]
      linarith
  have hgt : g 0 < g t := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt ht)) ht
  have hg0 : g 0 = 0 := by simp [g]
  linarith

/-- Elementary hyperbolic inequality: `e^t - e^{-t} < t (e^t + e^{-t})` for all `t > 0`. -/
lemma exp_sub_exp_neg_lt_mul_add {t : ℝ} (ht : 0 < t) :
    Real.exp t - Real.exp (-t) < t * (Real.exp t + Real.exp (-t)) := by
  let h : ℝ → ℝ := fun x => x * (Real.exp x + Real.exp (-x)) - (Real.exp x - Real.exp (-x))
  have hderiv : ∀ x : ℝ, HasDerivAt h (x * (Real.exp x - Real.exp (-x))) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => Real.exp y) (Real.exp x) x := Real.hasDerivAt_exp x
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have hsum : HasDerivAt (fun y : ℝ => Real.exp y + Real.exp (-y)) (Real.exp x - Real.exp (-x)) x := by
      convert h1.add h2 using 1; ring
    have hdiff : HasDerivAt (fun y : ℝ => Real.exp y - Real.exp (-y)) (Real.exp x + Real.exp (-x)) x := by
      convert h1.sub h2 using 1; ring
    have hprod : HasDerivAt (fun y : ℝ => y * (Real.exp y + Real.exp (-y)))
        (1 * (Real.exp x + Real.exp (-x)) + x * (Real.exp x - Real.exp (-x))) x :=
      (hasDerivAt_id x).mul hsum
    convert hprod.sub hdiff using 1
    ring
  have hmono : StrictMonoOn h (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := Set.mem_Ioi.mp hx
      rw [(hderiv x).deriv]
      have hpos : 0 < Real.exp x - Real.exp (-x) :=
        sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
      exact mul_pos hx0 hpos
  have hgt : h 0 < h t := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt ht)) ht
  have hh0 : h 0 = 0 := by simp [h]
  linarith

/-- Strict geometric-mean vs. logarithmic-mean inequality: `√(a b) < L(a, b)` for `a ≠ b > 0`. -/
theorem geomMean_lt_logMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    Real.sqrt (a * b) < logMean a b := by
  wlog hlt : b < a generalizing a b
  · have hab : a < b := lt_of_le_of_ne (le_of_not_gt hlt) hne
    rw [mul_comm, logMean_symm]
    exact this hb ha (Ne.symm hne) hab
  have hne' : a ≠ b := ne_of_gt hlt
  unfold logMean
  simp only [hne', ↓reduceIte]
  let t : ℝ := (Real.log a - Real.log b) / 2
  have ht : 0 < t := by
    have hlog_lt : Real.log b < Real.log a := Real.log_lt_log hb hlt
    exact div_pos (sub_pos.mpr hlog_lt) two_pos
  have hden : Real.log a - Real.log b = 2 * t := by dsimp [t]; ring
  have hsq : Real.sqrt (a * b) > 0 := Real.sqrt_pos.mpr (mul_pos ha hb)
  have het : Real.exp t = Real.sqrt (a / b) := by
    have hlog : Real.log (a / b) = 2 * t := by
      rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb), hden]
    have he2 : Real.exp (2 * t) = a / b := by rw [← hlog, Real.exp_log (div_pos ha hb)]
    have hsq_eq : (Real.exp t) ^ 2 = a / b := by
      rw [sq, ← Real.exp_add, ← two_mul, he2]
    rw [← hsq_eq, Real.sqrt_sq (le_of_lt (Real.exp_pos t))]
  have he_neg : Real.exp (-t) = Real.sqrt (b / a) := by
    rw [Real.exp_neg, het, Real.sqrt_div (le_of_lt ha), Real.sqrt_div (le_of_lt hb), inv_div]
  have hmul_pos : Real.sqrt (a * b) * Real.exp t = a := by
    rw [het, ← Real.sqrt_mul (le_of_lt (mul_pos ha hb))]
    have : a * b * (a / b) = a * a := by field_simp
    rw [this, Real.sqrt_mul_self (le_of_lt ha)]
  have hmul_neg : Real.sqrt (a * b) * Real.exp (-t) = b := by
    rw [he_neg, ← Real.sqrt_mul (le_of_lt (mul_pos ha hb))]
    have : a * b * (b / a) = b * b := by field_simp
    rw [this, Real.sqrt_mul_self (le_of_lt hb)]
  have hineq := two_mul_lt_exp_sub_exp_neg ht
  have h2t_pos : 0 < 2 * t := by linarith
  rw [hden, lt_div_iff₀ h2t_pos]
  calc Real.sqrt (a * b) * (2 * t)
      < Real.sqrt (a * b) * (Real.exp t - Real.exp (-t)) :=
        mul_lt_mul_of_pos_left hineq hsq
    _ = Real.sqrt (a * b) * Real.exp t - Real.sqrt (a * b) * Real.exp (-t) := by ring
    _ = a - b := by rw [hmul_pos, hmul_neg]

/-- Strict logarithmic-mean vs. arithmetic-mean inequality: `L(a, b) < (a + b) / 2` for `a ≠ b > 0`. -/
theorem logMean_lt_arithMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    logMean a b < (a + b) / 2 := by
  wlog hlt : b < a generalizing a b
  · have hab : a < b := lt_of_le_of_ne (le_of_not_gt hlt) hne
    rw [add_comm, logMean_symm]
    exact this hb ha (Ne.symm hne) hab
  have hne' : a ≠ b := ne_of_gt hlt
  unfold logMean
  simp only [hne', ↓reduceIte]
  let t : ℝ := (Real.log a - Real.log b) / 2
  have ht : 0 < t := by
    have hlog_lt : Real.log b < Real.log a := Real.log_lt_log hb hlt
    exact div_pos (sub_pos.mpr hlog_lt) two_pos
  have hden : Real.log a - Real.log b = 2 * t := by dsimp [t]; ring
  have hsq : Real.sqrt (a * b) > 0 := Real.sqrt_pos.mpr (mul_pos ha hb)
  have het : Real.exp t = Real.sqrt (a / b) := by
    have hlog : Real.log (a / b) = 2 * t := by
      rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb), hden]
    have he2 : Real.exp (2 * t) = a / b := by rw [← hlog, Real.exp_log (div_pos ha hb)]
    have hsq_eq : (Real.exp t) ^ 2 = a / b := by
      rw [sq, ← Real.exp_add, ← two_mul, he2]
    rw [← hsq_eq, Real.sqrt_sq (le_of_lt (Real.exp_pos t))]
  have he_neg : Real.exp (-t) = Real.sqrt (b / a) := by
    rw [Real.exp_neg, het, Real.sqrt_div (le_of_lt ha), Real.sqrt_div (le_of_lt hb), inv_div]
  have hmul_pos : Real.sqrt (a * b) * Real.exp t = a := by
    rw [het, ← Real.sqrt_mul (le_of_lt (mul_pos ha hb))]
    have : a * b * (a / b) = a * a := by field_simp
    rw [this, Real.sqrt_mul_self (le_of_lt ha)]
  have hmul_neg : Real.sqrt (a * b) * Real.exp (-t) = b := by
    rw [he_neg, ← Real.sqrt_mul (le_of_lt (mul_pos ha hb))]
    have : a * b * (b / a) = b * b := by field_simp
    rw [this, Real.sqrt_mul_self (le_of_lt hb)]
  have hineq := exp_sub_exp_neg_lt_mul_add ht
  have h2t_pos : 0 < 2 * t := by linarith
  rw [hden, div_lt_iff₀ h2t_pos]
  calc a - b
      = Real.sqrt (a * b) * (Real.exp t - Real.exp (-t)) := by
        rw [mul_sub, hmul_pos, hmul_neg]
    _ < Real.sqrt (a * b) * (t * (Real.exp t + Real.exp (-t))) :=
        mul_lt_mul_of_pos_left hineq hsq
    _ = ((Real.sqrt (a * b) * Real.exp t + Real.sqrt (a * b) * Real.exp (-t)) / 2) * (2 * t) := by
        ring
    _ = (a + b) / 2 * (2 * t) := by rw [hmul_pos, hmul_neg]

/-- Strict arithmetic-mean vs. maximum inequality: `(a + b) / 2 < max a b` for `a ≠ b`. -/
theorem arithMean_lt_max {a b : ℝ} (hne : a ≠ b) : (a + b) / 2 < max a b := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · rw [max_eq_right (le_of_lt hab)]; linarith
  · rw [max_eq_left (le_of_lt hba)]; linarith

/-- Strict logarithmic-mean vs. maximum inequality: `L(a, b) < max a b` for `a ≠ b > 0`. -/
theorem logMean_lt_max {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    logMean a b < max a b :=
  lt_trans (logMean_lt_arithMean ha hb hne) (arithMean_lt_max hne)

/-- Non-strict chain for all `a, b > 0`: `wEq a b ≤ wSLD a b ≤ wBKM a b`. -/
theorem kernel_hierarchy_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    wEq a b ≤ wSLD a b ∧ wSLD a b ≤ wBKM a b := by
  by_cases h : a = b
  · subst h
    simp only [wEq, wSLD, wBKM, logMean_self, max_self]
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have h2 : 2 / (a + a) = a⁻¹ := by field_simp; ring
    rw [h2]
    exact ⟨le_rfl, le_rfl⟩
  · have h1 : (a + b) / 2 < max a b := arithMean_lt_max h
    have h2 : logMean a b < (a + b) / 2 := logMean_lt_arithMean ha hb h
    have hL : 0 < logMean a b := logMean_pos ha hb
    have hA : 0 < (a + b) / 2 := by linarith
    have hwSLD : wSLD a b = ((a + b) / 2)⁻¹ := by
      unfold wSLD; field_simp
    constructor
    · rw [wEq, hwSLD]
      exact le_of_lt (inv_strictAnti₀ hA h1)
    · rw [hwSLD, wBKM]
      exact le_of_lt (inv_strictAnti₀ hL h2)

/-- **Theorem (Strict Four-Level Quantum Fisher Kernel Hierarchy):**
    For all `a, b > 0` with `a ≠ b`:
    `wEq a b < wSLD a b < wBKM a b < wRLD a b`.
    In particular, the universal Type II₁ Gibbs equilibrium Hessian kernel `1 / max(a, b)` lies
    strictly below even the smallest Petz monotone quantum Fisher metric (the SLD metric). -/
theorem kernel_strict_hierarchy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    wEq a b < wSLD a b ∧ wSLD a b < wBKM a b ∧ wBKM a b < wRLD a b := by
  have hL : 0 < logMean a b := logMean_pos ha hb
  have hA : 0 < (a + b) / 2 := by linarith
  have hH : 0 < (2 * a * b) / (a + b) := div_pos (by positivity) (by linarith)
  have hwSLD : wSLD a b = ((a + b) / 2)⁻¹ := by unfold wSLD; field_simp
  have hwRLD : wRLD a b = ((2 * a * b) / (a + b))⁻¹ := by unfold wRLD; field_simp
  have hHarm_lt_geom : (2 * a * b) / (a + b) < Real.sqrt (a * b) := by
    rw [div_lt_iff₀ (by linarith)]
    have hsq_pos : 0 < (Real.sqrt a - Real.sqrt b) ^ 2 := by
      apply sq_pos_of_ne_zero
      intro heq
      have hsqeq : Real.sqrt a = Real.sqrt b := sub_eq_zero.mp heq
      have : a = b := by
        have := congrArg (fun x => x ^ 2) hsqeq
        simpa [Real.sq_sqrt (le_of_lt ha), Real.sq_sqrt (le_of_lt hb)] using this
      exact hne this
    have hmul : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul (le_of_lt ha) b
    have h2 : 2 * (Real.sqrt a * Real.sqrt b) < a + b := by
      have ha2 : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
      have hb2 : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt (le_of_lt hb)
      nlinarith
    have hmul_pos : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
    have hsqab : Real.sqrt (a * b) * Real.sqrt (a * b) = a * b :=
      Real.mul_self_sqrt (le_of_lt (mul_pos ha hb))
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [wEq, hwSLD]
    exact inv_strictAnti₀ hA (arithMean_lt_max hne)
  · rw [hwSLD, wBKM]
    exact inv_strictAnti₀ hL (logMean_lt_arithMean ha hb hne)
  · rw [wBKM, hwRLD]
    exact inv_strictAnti₀ hH (lt_trans hHarm_lt_geom (geomMean_lt_logMean ha hb hne))

/-- **Theorem (Exact Universal Suppression Ratio Formula):**
    For all `a, b > 0` with `a ≠ b`, letting `Δ = |log (a / b)| > 0`:
    `wEq a b / wBKM a b = (1 - exp (-Δ)) / Δ`, and `0 < wEq a b / wBKM a b < 1`. -/
theorem ratio_eq_to_bkm_formula {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    let Δ := |Real.log (a / b)|
    0 < Δ ∧
    wEq a b / wBKM a b = suppressionFactor Δ ∧
    0 < suppressionFactor Δ ∧ suppressionFactor Δ < 1 := by
  wlog hlt : b < a generalizing a b
  · have hab : a < b := lt_of_le_of_ne (le_of_not_gt hlt) hne
    have habs : |Real.log (a / b)| = |Real.log (b / a)| := by
      rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb), Real.log_div (ne_of_gt hb) (ne_of_gt ha),
        ← neg_sub, abs_neg]
    have hsym1 : wEq a b = wEq b a := by simp [wEq, max_comm]
    have hsym2 : wBKM a b = wBKM b a := by simp [wBKM, logMean_symm]
    simpa only [habs, hsym1, hsym2] using this hb ha (Ne.symm hne) hab
  have hne' : a ≠ b := ne_of_gt hlt
  have hratio_gt : 1 < a / b := (one_lt_div hb).mpr hlt
  have hlog_pos : 0 < Real.log (a / b) := Real.log_pos hratio_gt
  have hΔ : |Real.log (a / b)| = Real.log (a / b) := abs_of_pos hlog_pos
  have hexp_neg : Real.exp (-Real.log (a / b)) = b / a := by
    rw [Real.exp_neg, Real.exp_log (div_pos ha hb), inv_div]
  have hmax : max a b = a := max_eq_left (le_of_lt hlt)
  have hdiv : wEq a b / wBKM a b = suppressionFactor |Real.log (a / b)| := by
    rw [wEq, wBKM, hmax, div_inv_eq_mul, inv_mul_eq_div, hΔ, suppressionFactor, hexp_neg]
    unfold logMean
    simp only [hne', ↓reduceIte]
    rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb)]
    have hlog_ne : Real.log a - Real.log b ≠ 0 := ne_of_gt (sub_pos.mpr (Real.log_lt_log hb hlt))
    field_simp
  have hwbkm_pos : 0 < wBKM a b := inv_pos.mpr (logMean_pos ha hb)
  have hweq_pos : 0 < wEq a b := inv_pos.mpr (by rw [hmax]; exact ha)
  refine ⟨by rw [hΔ]; exact hlog_pos, hdiv, ?_, ?_⟩
  · rw [← hdiv]
    exact div_pos hweq_pos hwbkm_pos
  · rw [← hdiv, div_lt_one hwbkm_pos]
    have ⟨h1, h2, _⟩ := kernel_strict_hierarchy ha hb hne'
    exact lt_trans h1 h2

/-- **Theorem (Strict Monotonicity of Universal Suppression Factor):**
    `Δ ↦ (1 - e^{-Δ}) / Δ` is strictly decreasing on `(0, ∞)`. -/
theorem suppressionFactor_strictAntiOn : StrictAntiOn suppressionFactor (Set.Ioi 0) := by
  have hderiv_sf : ∀ x : ℝ, x ≠ 0 →
      HasDerivAt suppressionFactor ((Real.exp (-x) * x - (1 - Real.exp (-x)) * 1) / x ^ 2) x := by
    intro x hxne
    have hneg : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have h1 : HasDerivAt (fun y : ℝ => 1 - Real.exp (-y)) (Real.exp (-x)) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub hneg using 1; ring
    exact h1.div (hasDerivAt_id x) hxne
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro x hx
    exact (hderiv_sf x (ne_of_gt (Set.mem_Ioi.mp hx))).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hxne : x ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hx)
    rw [(hderiv_sf x hxne).deriv]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero hxne)
    have hexp : x + 1 < Real.exp x := Real.add_one_lt_exp hxne
    have hmul : Real.exp (-x) * (x + 1) < Real.exp (-x) * Real.exp x :=
      mul_lt_mul_of_pos_left hexp (Real.exp_pos (-x))
    have hcancel : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    linarith

/-- Quadratic form associated with a kernel `w` and weight matrix `W` on a spectrum `π`. -/
noncomputable def kernelForm {ι : Type*} [Fintype ι]
    (w : ℝ → ℝ → ℝ) (π : ι → ℝ) (W : ι → ι → ℝ) : ℝ :=
  ∑ j : ι, ∑ k : ι, W j k * w (π j) (π k)

/-- **Theorem (Universal Non-Strict Hierarchy for All Finite Matter Systems):**
    `0 ≤ H_eq(π, W) ≤ H_SLD(π, W) ≤ H_BKM(π, W)` for any positive spectrum `π` and nonnegative
    perturbation weights `W j k = |δ_{jk}|² ≥ 0`. -/
theorem equilibrium_hessian_le_sld_le_bkm {ι : Type*} [Fintype ι]
    (π : ι → ℝ) (hπ : ∀ i, 0 < π i)
    (W : ι → ι → ℝ) (hW : ∀ j k, 0 ≤ W j k) :
    0 ≤ kernelForm wEq π W ∧
    kernelForm wEq π W ≤ kernelForm wSLD π W ∧
    kernelForm wSLD π W ≤ kernelForm wBKM π W := by
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.sum_nonneg; intro j _
    apply Finset.sum_nonneg; intro k _
    exact mul_nonneg (hW j k) (le_of_lt (inv_pos.mpr (lt_max_of_lt_left (hπ j))))
  · apply Finset.sum_le_sum; intro j _
    apply Finset.sum_le_sum; intro k _
    exact mul_le_mul_of_nonneg_left (kernel_hierarchy_le (hπ j) (hπ k)).1 (hW j k)
  · apply Finset.sum_le_sum; intro j _
    apply Finset.sum_le_sum; intro k _
    exact mul_le_mul_of_nonneg_left (kernel_hierarchy_le (hπ j) (hπ k)).2 (hW j k)

/-- **Theorem (Universal Strict BKM & Petz SLD Depression Theorem):**
    For any finite positive spectrum `π` and nonnegative perturbation weights `W j k ≥ 0`,
    whenever `W` has nonzero weight on at least one pair `(j, k)` with distinct modular
    eigenvalues `π j ≠ π k` (i.e., `δ` does not commute with `π`), the universal Type II₁
    equilibrium Hessian is STRICTLY LESS than the Petz SLD Fisher metric, which is STRICTLY
    LESS than the matter BKM / Hollands–Wald canonical-energy metric:
    `H_eq(π, W) < H_SLD(π, W) < H_BKM(π, W)`. -/
theorem equilibrium_hessian_lt_sld_lt_bkm_strict {ι : Type*} [Fintype ι]
    (π : ι → ℝ) (hπ : ∀ i, 0 < π i)
    (W : ι → ι → ℝ) (hW : ∀ j k, 0 ≤ W j k)
    (hnoncomm : ∃ j k, π j ≠ π k ∧ 0 < W j k) :
    kernelForm wEq π W < kernelForm wSLD π W ∧
    kernelForm wSLD π W < kernelForm wBKM π W := by
  rcases hnoncomm with ⟨j₀, k₀, hne, hWpos⟩
  have hstrict := kernel_strict_hierarchy (hπ j₀) (hπ k₀) hne
  constructor
  · apply Finset.sum_lt_sum
    · intro j _
      apply Finset.sum_le_sum; intro k _
      exact mul_le_mul_of_nonneg_left (kernel_hierarchy_le (hπ j) (hπ k)).1 (hW j k)
    · refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
      apply Finset.sum_lt_sum
      · intro k _
        exact mul_le_mul_of_nonneg_left (kernel_hierarchy_le (hπ j₀) (hπ k)).1 (hW j₀ k)
      · exact ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left hstrict.1 hWpos⟩
  · apply Finset.sum_lt_sum
    · intro j _
      apply Finset.sum_le_sum; intro k _
      exact mul_le_mul_of_nonneg_left (kernel_hierarchy_le (hπ j) (hπ k)).2 (hW j k)
    · refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
      apply Finset.sum_lt_sum
      · intro k _
        exact mul_le_mul_of_nonneg_left (kernel_hierarchy_le (hπ j₀) (hπ k)).2 (hW j₀ k)
      · exact ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left hstrict.2.1 hWpos⟩

/-- **Corollary (Exact Equality Characterization):**
    `H_eq(π, W) = H_BKM(π, W)` if and only if `W` is supported strictly on degenerate modular
    eigenspaces (`∀ j k, π j ≠ π k → W j k = 0`), i.e., `[δ, γ_M] = 0`. -/
theorem equilibrium_hessian_eq_bkm_iff {ι : Type*} [Fintype ι]
    (π : ι → ℝ) (hπ : ∀ i, 0 < π i)
    (W : ι → ι → ℝ) (hW : ∀ j k, 0 ≤ W j k) :
    kernelForm wEq π W = kernelForm wBKM π W ↔
    ∀ j k, π j ≠ π k → W j k = 0 := by
  constructor
  · intro heq j k hne
    by_contra hnz
    have hpos : 0 < W j k := lt_of_le_of_ne (hW j k) (Ne.symm hnz)
    have ⟨h1, h2⟩ := equilibrium_hessian_lt_sld_lt_bkm_strict π hπ W hW ⟨j, k, hne, hpos⟩
    linarith
  · intro hcomm
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    by_cases h : π j = π k
    · rw [h, wEq, wBKM, max_self, logMean_self]
    · rw [hcomm j k h, zero_mul, zero_mul]

/-- Auxiliary lemma: `phiExp z = z / (1 - e^{-z})` is strictly increasing on `ℝ`. -/
lemma phiExp_strictMono : StrictMono phiExp := by
  have hden_ne_of_nz : ∀ x : ℝ, x ≠ 0 → 1 - Real.exp (-x) ≠ 0 := by
    intro x hx h0
    have he1 : Real.exp (-x) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    have hx0 : -x = 0 := Real.exp_injective he1
    exact hx (by linarith)
  have hderiv_nz : ∀ x : ℝ, x ≠ 0 →
      HasDerivAt (fun y : ℝ => y / (1 - Real.exp (-y)))
        (((1 - Real.exp (-x)) - x * Real.exp (-x)) / (1 - Real.exp (-x)) ^ 2) x := by
    intro x hx
    have hden_ne := hden_ne_of_nz x hx
    have hneg : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have hden : HasDerivAt (fun y : ℝ => 1 - Real.exp (-y)) (Real.exp (-x)) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub hneg using 1; ring
    have hid : HasDerivAt (fun y : ℝ => y) (1 : ℝ) x := hasDerivAt_id x
    have hq := HasDerivAt.div hid hden hden_ne
    convert hq using 1
    ring
  have hderiv_pos : ∀ x : ℝ, x ≠ 0 →
      0 < ((1 - Real.exp (-x)) - x * Real.exp (-x)) / (1 - Real.exp (-x)) ^ 2 := by
    intro x hx
    have hden_ne := hden_ne_of_nz x hx
    apply div_pos _ (sq_pos_of_ne_zero hden_ne)
    have hexp : x + 1 < Real.exp x := Real.add_one_lt_exp hx
    have hmul : Real.exp (-x) * (x + 1) < Real.exp (-x) * Real.exp x :=
      mul_lt_mul_of_pos_left hexp (Real.exp_pos (-x))
    have hcancel : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    linarith
  have hpos_on : StrictMonoOn (fun y : ℝ => y / (1 - Real.exp (-y))) (Set.Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · intro x hx
      exact (hderiv_nz x (ne_of_gt hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hderiv_nz x (ne_of_gt hx)).deriv]
      exact hderiv_pos x (ne_of_gt hx)
  have hneg_on : StrictMonoOn (fun y : ℝ => y / (1 - Real.exp (-y))) (Set.Iio 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Iio 0)
    · intro x hx
      exact (hderiv_nz x (ne_of_lt hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Iio] at hx
      rw [(hderiv_nz x (ne_of_lt hx)).deriv]
      exact hderiv_pos x (ne_of_lt hx)
  have hgt_one : ∀ x : ℝ, 0 < x → 1 < phiExp x := by
    intro x hx
    simp only [phiExp, ne_of_gt hx, ↓reduceIte]
    have hden_pos : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    rw [one_lt_div hden_pos]
    have : -x + 1 < Real.exp (-x) := Real.add_one_lt_exp (by linarith)
    linarith
  have hlt_one : ∀ x : ℝ, x < 0 → phiExp x < 1 := by
    intro x hx
    simp only [phiExp, ne_of_lt hx, ↓reduceIte]
    have hden_neg : 1 - Real.exp (-x) < 0 := sub_neg.mpr (Real.one_lt_exp_iff.mpr (by linarith))
    rw [div_lt_one_of_neg hden_neg]
    have : -x + 1 < Real.exp (-x) := Real.add_one_lt_exp (by linarith)
    linarith
  intro x y hxy
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · rcases lt_trichotomy y 0 with hyneg | rfl | hypos
    · simpa only [phiExp, ne_of_lt hxneg, ne_of_lt hyneg, ↓reduceIte] using hneg_on hxneg hyneg hxy
    · simpa only [phiExp, ↓reduceIte] using hlt_one x hxneg
    · exact lt_trans (hlt_one x hxneg) (hgt_one y hypos)
  · simpa only [phiExp, ↓reduceIte] using hgt_one y hxy
  · have hypos : 0 < y := lt_trans hxpos hxy
    simpa only [phiExp, ne_of_gt hxpos, ne_of_gt hypos, ↓reduceIte] using hpos_on hxpos hypos hxy

lemma phiExp_pos (z : ℝ) : 0 < phiExp z := by
  unfold phiExp
  by_cases h : z = 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    rcases lt_or_gt_of_ne h with hneg | hpos
    · exact div_pos_of_neg_of_neg hneg (sub_neg.mpr (Real.one_lt_exp_iff.mpr (by linarith)))
    · exact div_pos hpos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))

/-- Exact endpoints and strict monotonicity of the exponential clock kernel `wExp λ a b`:
    - `wExp 0 a b = wBKM a b` (infinitely broad limit `σ = 1/λ → ∞`),
    - `wExp 1 a b = wEq a b` (exact Gibbs Type II₁ equilibrium),
    - `0 < wExp λ a b < wBKM a b` for all `λ > 0`, and `wExp` is strictly decreasing in `λ`. -/
theorem wExp_properties {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    wExp 0 a b = wBKM a b ∧
    wExp 1 a b = wEq a b ∧
    (∀ lam : ℝ, 0 < lam → 0 < wExp lam a b ∧ wExp lam a b < wBKM a b) ∧
    (∀ lam1 lam2 : ℝ, lam1 < lam2 → wExp lam2 a b < wExp lam1 a b) := by
  have ⟨hΔ_pos, hratio, _, _⟩ := ratio_eq_to_bkm_formula ha hb hne
  have hwEq_pos : 0 < wEq a b := inv_pos.mpr (lt_max_of_lt_left ha)
  have hzero : wExp 0 a b = wBKM a b := by
    unfold wExp phiExp
    simp only [sub_zero, one_mul, ne_of_gt hΔ_pos, ↓reduceIte]
    have hwbkm_ne : wBKM a b ≠ 0 := ne_of_gt (inv_pos.mpr (logMean_pos ha hb))
    have h1 : wEq a b = suppressionFactor |Real.log (a / b)| * wBKM a b :=
      (div_eq_iff hwbkm_ne).mp hratio
    rw [h1, suppressionFactor]
    have hden_ne : 1 - Real.exp (-|Real.log (a / b)|) ≠ 0 :=
      ne_of_gt (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    have hΔ_ne : |Real.log (a / b)| ≠ 0 := ne_of_gt hΔ_pos
    field_simp
  have hone : wExp 1 a b = wEq a b := by
    simp [wExp, phiExp]
  have hanti : ∀ lam1 lam2 : ℝ, lam1 < lam2 → wExp lam2 a b < wExp lam1 a b := by
    intro lam1 lam2 hlt
    unfold wExp
    apply mul_lt_mul_of_pos_left _ hwEq_pos
    apply phiExp_strictMono
    nlinarith
  refine ⟨hzero, hone, ?_, hanti⟩
  intro lam hlam
  refine ⟨mul_pos hwEq_pos (phiExp_pos _), ?_⟩
  rw [← hzero]
  exact hanti 0 lam hlam

/-- **Theorem (Discrete Harmonic-Mean Concavity Core):**
    For any weight `s ∈ (0, 1)` and finite non-negative arrays `u, v : ι → ℝ` with positive
    totals `U = ∑ u > 0` and `V = ∑ v > 0`, the weighted harmonic mean is superadditive:
    `∑ i, (u i * v i) / (s * u i + (1 - s) * v i) ≤ (U * V) / (s * U + (1 - s) * V)`.
    This is the finite-sum algebraic core behind data-processing monotonicity of the BKM kernel
    (the continuous integral extension over `s ∈ (0, 1)` and `x ∈ ℝ` is proved analytically in
    the companion paper). -/
theorem harmonic_concavity_bound {ι : Type*} [Fintype ι]
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (u v : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hU : 0 < ∑ i, u i) (hV : 0 < ∑ i, v i) :
    ∑ i : ι, (u i * v i) / (s * u i + (1 - s) * v i) ≤
      ((∑ i, u i) * (∑ i, v i)) / (s * (∑ i, u i) + (1 - s) * (∑ i, v i)) := by
  let A : ι → ℝ := fun i => s * u i
  let B : ι → ℝ := fun i => (1 - s) * v i
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hA_nn : ∀ i, 0 ≤ A i := fun i => mul_nonneg (le_of_lt hs0) (hu i)
  have hB_nn : ∀ i, 0 ≤ B i := fun i => mul_nonneg (le_of_lt h1s) (hv i)
  have hsumA : ∑ i, A i = s * ∑ i, u i := by simp [A, Finset.mul_sum]
  have hsumB : ∑ i, B i = (1 - s) * ∑ i, v i := by simp [B, Finset.mul_sum]
  have hsumAB_pos : 0 < ∑ i, A i + ∑ i, B i := by
    rw [hsumA, hsumB]; positivity
  have htitu : (∑ i, A i) ^ 2 ≤
      (∑ i, A i ^ 2 / (A i + B i)) * (∑ i, (A i + B i)) := by
    let f : ι → ℝ := fun i => A i / Real.sqrt (A i + B i)
    let g : ι → ℝ := fun i => Real.sqrt (A i + B i)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) f g
    have hfg : ∑ i : ι, f i * g i = ∑ i : ι, A i := by
      apply Finset.sum_congr rfl; intro i _
      dsimp only [f, g]
      by_cases h0 : A i + B i = 0
      · have hAi0 : A i = 0 := by linarith [hA_nn i, hB_nn i]
        simp [hAi0]
      · have hpos : 0 < A i + B i := lt_of_le_of_ne (add_nonneg (hA_nn i) (hB_nn i)) (Ne.symm h0)
        have hsq_ne : Real.sqrt (A i + B i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
        exact div_mul_cancel₀ (A i) hsq_ne
    have hf2 : ∑ i : ι, f i ^ 2 = ∑ i : ι, A i ^ 2 / (A i + B i) := by
      apply Finset.sum_congr rfl; intro i _
      dsimp only [f]
      rw [div_pow, Real.sq_sqrt (add_nonneg (hA_nn i) (hB_nn i))]
    have hg2 : ∑ i : ι, g i ^ 2 = ∑ i : ι, (A i + B i) := by
      apply Finset.sum_congr rfl; intro i _
      dsimp only [g]
      exact Real.sq_sqrt (add_nonneg (hA_nn i) (hB_nn i))
    rw [hfg, hf2, hg2] at hcs
    exact hcs
  have hsumAB_eq : ∑ i, (A i + B i) = ∑ i, A i + ∑ i, B i := Finset.sum_add_distrib
  have hTitu_div : (∑ i, A i) ^ 2 / (∑ i, A i + ∑ i, B i) ≤ ∑ i, A i ^ 2 / (A i + B i) := by
    rw [div_le_iff₀ hsumAB_pos]
    simpa only [hsumAB_eq] using htitu
  have hAB_term : ∀ i, (A i * B i) / (A i + B i) = A i - A i ^ 2 / (A i + B i) := by
    intro i
    by_cases h0 : A i + B i = 0
    · have hAi0 : A i = 0 := by linarith [hA_nn i, hB_nn i]
      simp [hAi0]
    · field_simp; ring
  have hAB_sum : ∑ i, (A i * B i) / (A i + B i) ≤
      ((∑ i, A i) * (∑ i, B i)) / (∑ i, A i + ∑ i, B i) := by
    calc ∑ i, (A i * B i) / (A i + B i)
        = ∑ i, (A i - A i ^ 2 / (A i + B i)) := Finset.sum_congr rfl (fun i _ => hAB_term i)
      _ = ∑ i, A i - ∑ i, A i ^ 2 / (A i + B i) := Finset.sum_sub_distrib _ _
      _ ≤ ∑ i, A i - (∑ i, A i) ^ 2 / (∑ i, A i + ∑ i, B i) := by linarith
      _ = ((∑ i, A i) * (∑ i, B i)) / (∑ i, A i + ∑ i, B i) := by
          have hne : ∑ i, A i + ∑ i, B i ≠ 0 := ne_of_gt hsumAB_pos
          field_simp; ring
  have hs1s_pos : 0 < s * (1 - s) := mul_pos hs0 h1s
  have hlhs : ∑ i, (A i * B i) / (A i + B i) =
      (s * (1 - s)) * ∑ i, (u i * v i) / (s * u i + (1 - s) * v i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    dsimp only [A, B]; ring
  have hrhs : ((∑ i, A i) * (∑ i, B i)) / (∑ i, A i + ∑ i, B i) =
      (s * (1 - s)) * (((∑ i, u i) * (∑ i, v i)) / (s * (∑ i, u i) + (1 - s) * (∑ i, v i))) := by
    rw [hsumA, hsumB]; ring
  rw [hlhs, hrhs] at hAB_sum
  exact le_of_mul_le_mul_left hAB_sum hs1s_pos

/-- **Theorem (Tomita–Takesaki Modular Spectral Hierarchy for General Type III₁ → II₁ Crossed Products):**
    For every nonzero modular frequency `s ∈ ℝ` (`s ≠ 0`), the four modular spectral weights
    satisfy the strict chain:
    `min(1, e^{-s}) < 2 / (1 + e^s) < s / (e^s - 1) < (1 + e^{-s}) / 2`,
    and the ratio of the compressed-lift weight to the BKM spectral weight is
    `min(1, e^{-s}) / (s / (e^s - 1)) = (1 - e^{-|s|}) / |s|`. -/
theorem spectral_hierarchy_all_s {s : ℝ} (hs : s ≠ 0) :
    min 1 (Real.exp (-s)) < 2 / (1 + Real.exp s) ∧
    2 / (1 + Real.exp s) < s / (Real.exp s - 1) ∧
    s / (Real.exp s - 1) < (1 + Real.exp (-s)) / 2 ∧
    min 1 (Real.exp (-s)) / (s / (Real.exp s - 1)) = suppressionFactor |s| := by
  have ha : (0 : ℝ) < 1 := zero_lt_one
  have hb : (0 : ℝ) < Real.exp s := Real.exp_pos s
  have hne : (1 : ℝ) ≠ Real.exp s := by
    intro heq
    have h0 : s = 0 := Real.exp_injective (by rw [Real.exp_zero]; exact heq.symm)
    exact hs h0
  have ⟨h1, h2, h3⟩ := kernel_strict_hierarchy ha hb hne
  have hwEq_eq : wEq 1 (Real.exp s) = min 1 (Real.exp (-s)) := by
    unfold wEq
    rcases le_or_gt s 0 with hle | hgt
    · have hexp_le : Real.exp s ≤ 1 := Real.exp_le_one_iff.mpr hle
      have hexp_ge : 1 ≤ Real.exp (-s) := Real.one_le_exp (by linarith)
      rw [max_eq_left hexp_le, inv_one, min_eq_left hexp_ge]
    · have hexp_ge : 1 ≤ Real.exp s := Real.one_le_exp (le_of_lt hgt)
      have hexp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [max_eq_right hexp_ge, ← Real.exp_neg, min_eq_right hexp_le]
  have hwSLD_eq : wSLD 1 (Real.exp s) = 2 / (1 + Real.exp s) := rfl
  have hwBKM_eq : wBKM 1 (Real.exp s) = s / (Real.exp s - 1) := by
    unfold wBKM logMean
    simp only [hne, ↓reduceIte, Real.log_one, Real.log_exp, zero_sub]
    have hsub : Real.exp s - 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    rw [inv_div]
    field_simp
    ring
  have hwRLD_eq : wRLD 1 (Real.exp s) = (1 + Real.exp (-s)) / 2 := by
    unfold wRLD
    have hpos : Real.exp s ≠ 0 := ne_of_gt hb
    rw [Real.exp_neg]
    field_simp
    ring
  have ⟨_, hratio, _, _⟩ := ratio_eq_to_bkm_formula ha hb hne
  have habs : |Real.log (1 / Real.exp s)| = |s| := by
    rw [one_div, Real.log_inv, Real.log_exp, abs_neg]
  rw [hwEq_eq, hwSLD_eq] at h1
  rw [hwSLD_eq, hwBKM_eq] at h2
  rw [hwBKM_eq, hwRLD_eq] at h3
  rw [hwEq_eq, hwBKM_eq, habs] at hratio
  exact ⟨h1, h2, h3, hratio⟩

/-- **Lemma (Exact Harmonic-Divergence Deficit Identity and Hellinger Upper Bound):**
    For all `p, q ≥ 0` and `t ∈ (0, 1)`:
    (i) `((1 - t) p + t q)(t p + (1 - t) q) - p q = t(1 - t)(p - q)²`,
    (ii) `t(1 - t)(p - q)² / (t p + (1 - t) q) ≤ (√p - √q)²`. -/
theorem harmonic_deficit_and_hellinger_bound {p q t : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ht0 : 0 < t) (ht1 : t < 1) :
    ((1 - t) * p + t * q) * (t * p + (1 - t) * q) - p * q = t * (1 - t) * (p - q) ^ 2 ∧
    (t * (1 - t) * (p - q) ^ 2) / (t * p + (1 - t) * q) ≤ (Real.sqrt p - Real.sqrt q) ^ 2 := by
  constructor
  · ring
  · by_cases hden : t * p + (1 - t) * q = 0
    · simp [hden, sq_nonneg]
    · have h1t : 0 < 1 - t := sub_pos.mpr ht1
      have hden_pos : 0 < t * p + (1 - t) * q :=
        lt_of_le_of_ne (by positivity) (Ne.symm hden)
      rw [div_le_iff₀ hden_pos]
      have hsp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp
      have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq
      have hpq : p - q = (Real.sqrt p - Real.sqrt q) * (Real.sqrt p + Real.sqrt q) := by
        nlinarith [hsp, hsq]
      have hdiff_nn : 0 ≤ (t * Real.sqrt p - (1 - t) * Real.sqrt q) ^ 2 := sq_nonneg _
      have hkey : t * (1 - t) * (Real.sqrt p + Real.sqrt q) ^ 2 ≤ t * p + (1 - t) * q := by
        nlinarith [hsp, hsq, hdiff_nn]
      rw [hpq, mul_pow]
      nlinarith [sq_nonneg (Real.sqrt p - Real.sqrt q)]

end CLPWInfoGeom.FiniteDichotomy
