import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Universal Spectral-Measure Transfer Inequalities for Type III₁ → II₁ Crossed Products

This module formalizes the general measure-theoretic spectral transfer domination and
non-equilibrium Pareto inequalities for arbitrary finite Borel measures `μ : Measure ℝ`
(representing the Tomita–Takesaki modular spectral measure `dμ_y(s) = d⟨y Ω, E_K(s) y Ω⟩`
of a bounded self-adjoint perturbation `y ∈ M` in any Type III₁ von Neumann algebra):

1. **Pointwise 4-Level Modular-Spectral Hierarchy (`K_pointwise_strict`, `K_pointwise_le`):**
   For every `s ≠ 0`:
   `0 < K_eq s < K_SLD s < K_BKM s < K_RLD s`
   with `K_eq s / K_BKM s = (1 - exp (-|s|)) / |s|`.
2. **Automatic Integrability from KMS Finiteness (`integrable_kernels_of_kms_finite`):**
   Because KMS symmetry of `dμ_y` enforces `∫ exp (-s) dμ_y(s) = ‖y Ω‖² < ∞`, every finite
   measure `μ` with `Integrable (fun s => Real.exp (-s)) μ` automatically makes all four
   transfer kernels `K_eq`, `K_SLD`, `K_BKM`, `K_RLD` (and every dominated non-equilibrium
   clock kernel `K_P`) Bochner-integrable.
3. **General Spectral-Measure Domination (`spectral_measure_domination`,
   `spectral_measure_strict_domination`, `spectral_measure_eq_bkm_iff_centralizer`):**
   For every KMS-finite Borel measure `μ` on `ℝ`:
   `∫ K_eq dμ ≤ ∫ K_SLD dμ ≤ ∫ K_BKM dμ ≤ ∫ K_RLD dμ`,
   with strict inequality at EVERY step whenever `μ ({0}ᶜ) ≠ 0` (i.e. `y ∉ M_ω`), and
   `∫ K_eq dμ = ∫ K_BKM dμ ↔ μ ({0}ᶜ) = 0`.
4. **General Non-Equilibrium Profile-Independent Deficit & Type III₁ Pareto Floor
   (`cOmega_pos_of_ne_zero`, `cOmega_le_sq_div_four`, `spectral_measure_deficit_lower_bound`,
   `spectral_measure_cutoff_deficit_bound`, `spectral_measure_minimax_balance`):**
   For any measurable non-equilibrium clock kernel `K_P` satisfying the pointwise deficit lower
   bound `K_BKM s - K_P s ≥ K_BKM s * (cOmega s / (μ_clk + |s| / 2) ^ 2)`:
   - Full spectral-measure deficit lower bound over all of `ℝ` (no spectral gap required!),
   - Explicit cutoff lower bound on `[-Λ, Λ]` with strictly positive constant whenever
     `μ (Set.Icc (-Λ) Λ \ {0}) ≠ 0`,
   - Universal cube-root minimax Pareto floor `C_Λ / S₀² ≤ max(ε_geom + Λ / (2 S₀), ε_tot)³`.

Complete kernel-checked proofs strictly in `[propext, Classical.choice, Quot.sound]`.
-/

namespace CLPWInfoGeom.SpectralTransfer

open MeasureTheory Set

/-- Equilibrium Gibbs-clock modular-spectral transfer kernel `K_eq(s) = min(1, e^{-s})`. -/
noncomputable def K_eq (s : ℝ) : ℝ := min 1 (Real.exp (-s))

/-- Petz SLD-floor modular-spectral transfer kernel `K_SLD(s) = 2 / (1 + e^s)`. -/
noncomputable def K_SLD (s : ℝ) : ℝ := 2 / (1 + Real.exp s)

/-- Matter BKM modular-spectral transfer kernel `K_BKM(s) = s / (e^s - 1)` (`1` at `s = 0`). -/
noncomputable def K_BKM (s : ℝ) : ℝ := if s = 0 then 1 else s / (Real.exp s - 1)

/-- Petz RLD-ceiling modular-spectral transfer kernel `K_RLD(s) = (1 + e^{-s}) / 2`. -/
noncomputable def K_RLD (s : ℝ) : ℝ := (1 + Real.exp (-s)) / 2

/-- Universal harmonic-divergence coefficient `c(s) = |s| (sinh |s| - |s|) / (4 sinh²(|s|/2))`. -/
noncomputable def cOmega (s : ℝ) : ℝ :=
  if s = 0 then 0 else |s| * (Real.sinh |s| - |s|) / (4 * (Real.sinh (|s| / 2)) ^ 2)

/-- Universal Gibbs-to-BKM suppression ratio `S(ω) = (1 - e^{-ω}) / ω`. -/
noncomputable def suppressionFactor (ω : ℝ) : ℝ := (1 - Real.exp (-ω)) / ω

/-! ### Elementary hyperbolic inequalities -/

lemma two_mul_lt_exp_sub_exp_neg {t : ℝ} (ht : 0 < t) :
    2 * t < Real.exp t - Real.exp (-t) := by
  let g : ℝ → ℝ := fun x => Real.exp x - Real.exp (-x) - 2 * x
  have hderiv : ∀ x : ℝ, HasDerivAt g (Real.exp x + Real.exp (-x) - 2) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => Real.exp y) (Real.exp x) x := Real.hasDerivAt_exp x
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have h3 : HasDerivAt (fun y : ℝ => 2 * y) (2 * 1) x := (hasDerivAt_id x).const_mul 2
    convert (h1.sub h2).sub h3 using 1; ring
  have hmono : StrictMonoOn g (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := Set.mem_Ioi.mp hx
      rw [(hderiv x).deriv]
      have hsq : 0 < (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 :=
        sq_pos_of_ne_zero (ne_of_gt (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))))
      have hx1 : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
        rw [← Real.exp_add]; ring_nf
      have hx2 : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
        rw [← Real.exp_add]; ring_nf
      have hx3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [hx1, hx2, hx3]
  have hgt : g 0 < g t := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt ht)) ht
  have hg0 : g 0 = 0 := by simp [g]
  linarith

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
    convert hprod.sub hdiff using 1; ring
  have hmono : StrictMonoOn h (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := Set.mem_Ioi.mp hx
      rw [(hderiv x).deriv]
      exact mul_pos hx0 (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
  have hgt : h 0 < h t := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt ht)) ht
  have hh0 : h 0 = 0 := by simp [h]
  linarith

/-- For all `w > 0`, `w < Real.sinh w`. -/
lemma lt_sinh_of_pos {w : ℝ} (hw : 0 < w) : w < Real.sinh w := by
  rw [Real.sinh_eq]
  have h := two_mul_lt_exp_sub_exp_neg hw
  linarith

lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

lemma hasDerivAt_sinh_aux (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have h1 : HasDerivAt (fun y : ℝ => Real.exp y) (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  have h3 : HasDerivAt (fun y : ℝ => (Real.exp y - Real.exp (-y)) / 2)
      ((Real.exp x - Real.exp (-x) * (-1)) / 2) x := (h1.sub h2).div_const 2
  have hfun : (fun y : ℝ => (Real.exp y - Real.exp (-y)) / 2) = Real.sinh := by
    funext y; exact (Real.sinh_eq y).symm
  rw [hfun] at h3
  convert h3 using 1
  rw [Real.cosh_eq]; ring

lemma hasDerivAt_cosh_aux (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have h1 : HasDerivAt (fun y : ℝ => Real.exp y) (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  have h3 : HasDerivAt (fun y : ℝ => (Real.exp y + Real.exp (-y)) / 2)
      ((Real.exp x + Real.exp (-x) * (-1)) / 2) x := (h1.add h2).div_const 2
  have hfun : (fun y : ℝ => (Real.exp y + Real.exp (-y)) / 2) = Real.cosh := by
    funext y; exact (Real.cosh_eq y).symm
  rw [hfun] at h3
  convert h3 using 1
  rw [Real.sinh_eq]; ring

/-- For all `w > 0`, `Real.sinh w - w ≤ w * (Real.sinh (w / 2)) ^ 2`. -/
lemma sinh_sub_le_mul_sinh_half_sq {w : ℝ} (hw : 0 < w) :
    Real.sinh w - w ≤ w * (Real.sinh (w / 2)) ^ 2 := by
  -- Equivalent to f(w) := w * cosh w + w - 2 * sinh w ≥ 0, since 2 sinh²(w/2) = cosh w - 1.
  have hsq : 2 * (Real.sinh (w / 2)) ^ 2 = Real.cosh w - 1 := by
    rw [Real.sinh_eq, Real.cosh_eq]
    have e1 : Real.exp (w / 2) * Real.exp (w / 2) = Real.exp w := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(w / 2)) * Real.exp (-(w / 2)) = Real.exp (-w) := by
      rw [← Real.exp_add]; ring_nf
    have e3 : Real.exp (w / 2) * Real.exp (-(w / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [e1, e2, e3]
  let f : ℝ → ℝ := fun x => x * Real.cosh x + x - 2 * Real.sinh x
  let fp : ℝ → ℝ := fun x => x * Real.sinh x - Real.cosh x + 1
  have hderiv_f : ∀ x : ℝ, HasDerivAt f (fp x) x := by
    intro x
    have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have h1 : HasDerivAt (fun y : ℝ => y * Real.cosh y) (1 * Real.cosh x + x * Real.sinh x) x :=
      hid.mul (hasDerivAt_cosh_aux x)
    have h3 : HasDerivAt (fun y : ℝ => 2 * Real.sinh y) (2 * Real.cosh x) x :=
      (hasDerivAt_sinh_aux x).const_mul 2
    convert (h1.add hid).sub h3 using 1
    dsimp only [fp]; ring
  have hderiv_fp : ∀ x : ℝ, HasDerivAt fp (x * Real.cosh x) x := by
    intro x
    have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have h1 : HasDerivAt (fun y : ℝ => y * Real.sinh y) (1 * Real.sinh x + x * Real.cosh x) x :=
      hid.mul (hasDerivAt_sinh_aux x)
    have h2 : HasDerivAt Real.cosh (Real.sinh x) x := hasDerivAt_cosh_aux x
    have h3 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x (1 : ℝ)
    convert (h1.sub h2).add h3 using 1
    ring
  have hfp_mono : StrictMonoOn fp (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun x _ => (hderiv_fp x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hderiv_fp x).deriv]
      exact mul_pos (Set.mem_Ioi.mp hx) (Real.cosh_pos x)
  have hf_mono : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun x _ => (hderiv_f x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hderiv_f x).deriv]
      have hx0 : 0 < x := Set.mem_Ioi.mp hx
      have hgt : fp 0 < fp x := hfp_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hx0)) hx0
      have hfp0 : fp 0 = 0 := by simp [fp]
      linarith
  have hf_pos : 0 < f w := by
    have hgt : f 0 < f w := hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hw)) hw
    have hf0 : f 0 = 0 := by simp [f]
    linarith
  -- f w = w * cosh w + w - 2 * sinh w > 0 ↔ 2 * (sinh w - w) < w * (cosh w - 1) = 2 * w * sinh²(w/2)
  nlinarith [hsq, hf_pos]

/-- Strict positivity of `cOmega s` for every `s ≠ 0`. -/
theorem cOmega_pos_of_ne_zero {s : ℝ} (hs : s ≠ 0) : 0 < cOmega s := by
  unfold cOmega
  simp only [hs, ↓reduceIte]
  have habs : 0 < |s| := abs_pos.mpr hs
  have hnum : 0 < |s| * (Real.sinh |s| - |s|) :=
    mul_pos habs (sub_pos.mpr (lt_sinh_of_pos habs))
  have hsh : 0 < Real.sinh (|s| / 2) := sinh_pos_of_pos (by linarith)
  have hden : 0 < 4 * (Real.sinh (|s| / 2)) ^ 2 := by positivity
  exact div_pos hnum hden

/-- Nonnegativity of `cOmega s` for all `s : ℝ`. -/
lemma cOmega_nonneg (s : ℝ) : 0 ≤ cOmega s := by
  by_cases hs : s = 0
  · simp [cOmega, hs]
  · exact le_of_lt (cOmega_pos_of_ne_zero hs)

/-- **Uniform Quadratic Ceiling for `c(s)`:** `cOmega s ≤ (|s| / 2) ^ 2` for every `s : ℝ`.
    This implies `0 ≤ cOmega s / (μ + |s|/2)² ≤ 1` for every `μ ≥ 0` and every `s ∈ ℝ`,
    guaranteeing automatic Bochner integrability of the non-equilibrium deficit integrand! -/
theorem cOmega_le_sq_div_four (s : ℝ) : cOmega s ≤ (|s| / 2) ^ 2 := by
  by_cases hs : s = 0
  · simp [cOmega, hs]
  · unfold cOmega
    simp only [hs, ↓reduceIte]
    have habs : 0 < |s| := abs_pos.mpr hs
    have hsh : 0 < Real.sinh (|s| / 2) := sinh_pos_of_pos (by linarith)
    have hden : 0 < 4 * (Real.sinh (|s| / 2)) ^ 2 := by positivity
    rw [div_le_iff₀ hden]
    have hbound := sinh_sub_le_mul_sinh_half_sq habs
    have hmul : |s| * (Real.sinh |s| - |s|) ≤ |s| * (|s| * (Real.sinh (|s| / 2)) ^ 2) :=
      mul_le_mul_of_nonneg_left hbound (le_of_lt habs)
    linarith

/-! ### Pointwise 4-Level Modular-Spectral Hierarchy -/

/-- **Pointwise Strict 4-Level Modular-Spectral Hierarchy:**
    For every `s ≠ 0`, `0 < K_eq s < K_SLD s < K_BKM s < K_RLD s`, and
    `K_eq s / K_BKM s = (1 - e^{-|s|}) / |s|`. -/
theorem K_pointwise_strict {s : ℝ} (hs : s ≠ 0) :
    0 < K_eq s ∧
    K_eq s < K_SLD s ∧
    K_SLD s < K_BKM s ∧
    K_BKM s < K_RLD s ∧
    K_eq s / K_BKM s = suppressionFactor |s| := by
  unfold K_eq K_SLD K_BKM K_RLD suppressionFactor
  simp only [hs, ↓reduceIte]
  have hes : 0 < Real.exp s := Real.exp_pos s
  have hems : 0 < Real.exp (-s) := Real.exp_pos (-s)
  have h1 : 0 < min 1 (Real.exp (-s)) := lt_min one_pos hems
  -- Step 1: min(1, e^{-s}) < 2 / (1 + e^s)
  have h2 : min 1 (Real.exp (-s)) < 2 / (1 + Real.exp s) := by
    rw [lt_div_iff₀ (by linarith)]
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · have hexp_lt : Real.exp s < 1 := Real.exp_lt_one_iff.mpr hneg
      have hmin : min 1 (Real.exp (-s)) = 1 :=
        min_eq_left (le_of_lt (Real.one_lt_exp_iff.mpr (by linarith)))
      rw [hmin]; linarith
    · have hexp_gt : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hpos
      have hmin : min 1 (Real.exp (-s)) = Real.exp (-s) :=
        min_eq_right (le_of_lt (Real.exp_lt_one_iff.mpr (by linarith)))
      rw [hmin]
      have hprod : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
      have hems_lt : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      nlinarith [hprod, hems_lt]
  -- Step 2: 2 / (1 + e^s) < s / (e^s - 1)
  have h3 : 2 / (1 + Real.exp s) < s / (Real.exp s - 1) := by
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · have ht : 0 < -s / 2 := by linarith
      have hineq := exp_sub_exp_neg_lt_mul_add ht
      have hden_neg : Real.exp s - 1 < 0 := sub_neg.mpr (Real.exp_lt_one_iff.mpr hneg)
      have he1 : Real.exp (-s / 2) * Real.exp (s / 2) = 1 := by rw [← Real.exp_add]; ring_nf; simp
      have he2 : Real.exp (s / 2) * Real.exp (s / 2) = Real.exp s := by rw [← Real.exp_add]; ring_nf
      have hsh : Real.exp (s / 2) > 0 := Real.exp_pos (s / 2)
      have hmul : Real.exp (s / 2) * (Real.exp (-s / 2) - Real.exp (-(-s / 2))) <
          Real.exp (s / 2) * ((-s / 2) * (Real.exp (-s / 2) + Real.exp (-(-s / 2)))) :=
        mul_lt_mul_of_pos_left hineq hsh
      have hsimp : 1 - Real.exp s < (-s / 2) * (1 + Real.exp s) := by
        have hneg2 : -(-s / 2) = s / 2 := by ring
        rw [hneg2] at hmul
        nlinarith [hmul, he1, he2]
      -- Equivalently 2 * (1 - e^s) < (-s) * (1 + e^s) → 2 / (1 + e^s) < (-s) / (1 - e^s) = s / (e^s - 1)
      have heq_div : s / (Real.exp s - 1) = (-s) / (1 - Real.exp s) := by
        rw [← neg_div_neg_eq]; ring_nf
      rw [heq_div, div_lt_div_iff₀ (by linarith) (by linarith)]
      linarith
    · have ht : 0 < s / 2 := by linarith
      have hineq := exp_sub_exp_neg_lt_mul_add ht
      have hden_pos : 0 < Real.exp s - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)
      have he1 : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by rw [← Real.exp_add]; simp
      have he2 : Real.exp (s / 2) * Real.exp (s / 2) = Real.exp s := by rw [← Real.exp_add]; ring_nf
      have hsh : Real.exp (s / 2) > 0 := Real.exp_pos (s / 2)
      have hmul : Real.exp (s / 2) * (Real.exp (s / 2) - Real.exp (-(s / 2))) <
          Real.exp (s / 2) * ((s / 2) * (Real.exp (s / 2) + Real.exp (-(s / 2)))) :=
        mul_lt_mul_of_pos_left hineq hsh
      have hsimp : Real.exp s - 1 < (s / 2) * (Real.exp s + 1) := by nlinarith [hmul, he1, he2]
      rw [div_lt_div_iff₀ (by linarith) hden_pos]
      linarith
  -- Step 3: s / (e^s - 1) < (1 + e^{-s}) / 2
  have h4 : s / (Real.exp s - 1) < (1 + Real.exp (-s)) / 2 := by
    have hprod : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · have h2 := two_mul_lt_exp_sub_exp_neg (show 0 < -s by linarith)
      have hexp_lt : Real.exp s < 1 := Real.exp_lt_one_iff.mpr hneg
      have heq_div : s / (Real.exp s - 1) = (-s) / (1 - Real.exp s) := by
        rw [← neg_div_neg_eq]; ring_nf
      rw [heq_div, div_lt_div_iff₀ (by linarith) two_pos]
      have hprod2 : (1 + Real.exp (-s)) * (1 - Real.exp s) = Real.exp (-s) - Real.exp s := by
        nlinarith [hprod]
      have hneg4 : -(-s) = s := by ring
      rw [hneg4] at h2
      linarith
    · have h2 := two_mul_lt_exp_sub_exp_neg hpos
      have hden_pos : 0 < Real.exp s - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)
      rw [div_lt_div_iff₀ hden_pos two_pos]
      have hprod2 : (1 + Real.exp (-s)) * (Real.exp s - 1) = Real.exp s - Real.exp (-s) := by
        nlinarith [hprod]
      linarith
  -- Step 4: ratio K_eq / K_BKM = (1 - exp(-|s|)) / |s|
  have h5 : min 1 (Real.exp (-s)) / (s / (Real.exp s - 1)) = (1 - Real.exp (-|s|)) / |s| := by
    have hprod : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · have hmin : min 1 (Real.exp (-s)) = 1 :=
        min_eq_left (le_of_lt (Real.one_lt_exp_iff.mpr (by linarith)))
      have habs : |s| = -s := abs_of_neg hneg
      rw [hmin, habs, neg_neg]
      have hne1 : Real.exp s - 1 ≠ 0 := ne_of_lt (sub_neg.mpr (Real.exp_lt_one_iff.mpr hneg))
      field_simp [hs, hne1]
      ring
    · have hmin : min 1 (Real.exp (-s)) = Real.exp (-s) :=
        min_eq_right (le_of_lt (Real.exp_lt_one_iff.mpr (by linarith)))
      have habs : |s| = s := abs_of_pos hpos
      rw [hmin, habs]
      have hne1 : Real.exp s - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos))
      field_simp [hs, hne1]
      nlinarith [hprod]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Non-strict 4-level hierarchy for all `s : ℝ` (with equality at `s = 0`). -/
theorem K_pointwise_le (s : ℝ) :
    0 < K_eq s ∧ K_eq s ≤ K_SLD s ∧ K_SLD s ≤ K_BKM s ∧ K_BKM s ≤ K_RLD s := by
  by_cases hs : s = 0
  · subst hs
    simp only [K_eq, K_SLD, K_BKM, K_RLD, neg_zero, Real.exp_zero, min_self, ↓reduceIte]
    norm_num
  · rcases K_pointwise_strict hs with ⟨h1, h2, h3, h4, _⟩
    exact ⟨h1, le_of_lt h2, le_of_lt h3, le_of_lt h4⟩

lemma K_eq_pos (s : ℝ) : 0 < K_eq s := (K_pointwise_le s).1
lemma K_SLD_pos (s : ℝ) : 0 < K_SLD s := lt_of_lt_of_le (K_pointwise_le s).1 (K_pointwise_le s).2.1
lemma K_BKM_pos (s : ℝ) : 0 < K_BKM s :=
  lt_of_lt_of_le (K_SLD_pos s) (K_pointwise_le s).2.2.1
lemma K_RLD_pos (s : ℝ) : 0 < K_RLD s :=
  lt_of_lt_of_le (K_BKM_pos s) (K_pointwise_le s).2.2.2

/-! ### Measurability and Automatic KMS Integrability -/

lemma measurable_K_eq : Measurable K_eq :=
  measurable_const.min (Real.continuous_exp.comp continuous_neg).measurable

lemma measurable_K_SLD : Measurable K_SLD :=
  measurable_const.div (measurable_const.add Real.continuous_exp.measurable)

lemma measurable_K_BKM : Measurable K_BKM := by
  unfold K_BKM
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact measurable_id.div (Real.continuous_exp.measurable.sub measurable_const)

lemma measurable_K_RLD : Measurable K_RLD :=
  (measurable_const.add (Real.continuous_exp.comp continuous_neg).measurable).div_const 2

lemma measurable_cOmega : Measurable cOmega := by
  unfold cOmega
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  have habs : Measurable (fun s : ℝ => |s|) := continuous_abs.measurable
  have hsinh : Measurable (fun s : ℝ => Real.sinh |s|) := Real.continuous_sinh.measurable.comp habs
  have hsh2 : Measurable (fun s : ℝ => Real.sinh (|s| / 2)) :=
    Real.continuous_sinh.measurable.comp (habs.div_const 2)
  exact (habs.mul (hsinh.sub habs)).div ((hsh2.pow_const 2).const_mul 4)

/-- **Automatic Integrability from KMS Finiteness:**
    For any finite Borel measure `μ` on `ℝ` satisfying the KMS finiteness condition
    `Integrable (fun s => Real.exp (-s)) μ` (which holds automatically for the modular spectral
    measure `dμ_y` of any bounded self-adjoint `y ∈ M`, since `∫ e^{-s} dμ_y(s) = ‖y Ω‖² < ∞`),
    all four spectral transfer kernels `K_eq`, `K_SLD`, `K_BKM`, `K_RLD` are automatically
    Bochner-integrable with respect to `μ`. -/
theorem integrable_kernels_of_kms_finite {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hkms : Integrable (fun s => Real.exp (-s)) μ) :
    Integrable K_eq μ ∧ Integrable K_SLD μ ∧ Integrable K_BKM μ ∧ Integrable K_RLD μ := by
  have hRLD : Integrable K_RLD μ := by
    unfold K_RLD
    exact ((integrable_const (1 : ℝ)).add hkms).div_const 2
  have hBKM : Integrable K_BKM μ := by
    refine hRLD.mono' measurable_K_BKM.aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (le_of_lt (K_BKM_pos s))]
    exact (K_pointwise_le s).2.2.2
  have hSLD : Integrable K_SLD μ := by
    refine hRLD.mono' measurable_K_SLD.aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (le_of_lt (K_SLD_pos s))]
    exact le_trans (K_pointwise_le s).2.2.1 (K_pointwise_le s).2.2.2
  have hEq : Integrable K_eq μ := by
    refine hRLD.mono' measurable_K_eq.aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (le_of_lt (K_eq_pos s))]
    exact le_trans (K_pointwise_le s).2.1 (le_trans (K_pointwise_le s).2.2.1 (K_pointwise_le s).2.2.2)
  exact ⟨hEq, hSLD, hBKM, hRLD⟩

/-! ### Universal Spectral-Measure Domination Theorems -/

/-- **General Spectral-Measure Transfer Domination Theorem:**
    For EVERY finite Borel measure `μ` on `ℝ` with `Integrable (fun s => Real.exp (-s)) μ`:
    `∫ K_eq dμ ≤ ∫ K_SLD dμ ≤ ∫ K_BKM dμ ≤ ∫ K_RLD dμ`. -/
theorem spectral_measure_domination {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hkms : Integrable (fun s => Real.exp (-s)) μ) :
    (∫ s, K_eq s ∂μ) ≤ (∫ s, K_SLD s ∂μ) ∧
    (∫ s, K_SLD s ∂μ) ≤ (∫ s, K_BKM s ∂μ) ∧
    (∫ s, K_BKM s ∂μ) ≤ (∫ s, K_RLD s ∂μ) := by
  rcases integrable_kernels_of_kms_finite hkms with ⟨hEq, hSLD, hBKM, hRLD⟩
  refine ⟨?_, ?_, ?_⟩
  · exact integral_mono hEq hSLD (fun s => (K_pointwise_le s).2.1)
  · exact integral_mono hSLD hBKM (fun s => (K_pointwise_le s).2.2.1)
  · exact integral_mono hBKM hRLD (fun s => (K_pointwise_le s).2.2.2)

/-- Helper: strict integral inequality when `f ≤ g` everywhere and `f s < g s` for all `s ≠ 0`,
    provided `μ ({0}ᶜ) ≠ 0`. -/
private lemma integral_lt_of_strict_off_zero {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hle : ∀ s, f s ≤ g s) (hlt : ∀ s, s ≠ 0 → f s < g s)
    (hsupp : μ ({(0 : ℝ)}ᶜ) ≠ 0) :
    (∫ s, f s ∂μ) < (∫ s, g s ∂μ) := by
  have hdiff_int : Integrable (fun s => g s - f s) μ := hg.sub hf
  have hnonneg : 0 ≤ᵐ[μ] (fun s => g s - f s) :=
    Filter.Eventually.of_forall fun s => sub_nonneg.mpr (hle s)
  have hpos_int : 0 < ∫ s, (g s - f s) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae hnonneg hdiff_int]
    have hsub : ({(0 : ℝ)}ᶜ : Set ℝ) ⊆ Function.support (fun s => g s - f s) := by
      intro s hs
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hs
      exact ne_of_gt (sub_pos.mpr (hlt s hs))
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hsupp) (measure_mono hsub)
  rw [integral_sub hg hf] at hpos_int
  linarith

/-- **Universal Strict Spectral-Measure Domination Theorem (Type III₁ → II₁ Petz-Floor Depression):**
    Whenever `μ ({0}ᶜ) ≠ 0` (i.e. `y` does not lie in the modular centralizer `M_ω`), ALL THREE
    inequalities in the 4-level spectral transfer chain are STRICT:
    `∫ K_eq dμ < ∫ K_SLD dμ < ∫ K_BKM dμ < ∫ K_RLD dμ`. -/
theorem spectral_measure_strict_domination {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hkms : Integrable (fun s => Real.exp (-s)) μ)
    (hnoncent : μ ({(0 : ℝ)}ᶜ) ≠ 0) :
    (∫ s, K_eq s ∂μ) < (∫ s, K_SLD s ∂μ) ∧
    (∫ s, K_SLD s ∂μ) < (∫ s, K_BKM s ∂μ) ∧
    (∫ s, K_BKM s ∂μ) < (∫ s, K_RLD s ∂μ) := by
  rcases integrable_kernels_of_kms_finite hkms with ⟨hEq, hSLD, hBKM, hRLD⟩
  refine ⟨?_, ?_, ?_⟩
  · exact integral_lt_of_strict_off_zero hEq hSLD
      (fun s => (K_pointwise_le s).2.1) (fun s hs => (K_pointwise_strict hs).2.1) hnoncent
  · exact integral_lt_of_strict_off_zero hSLD hBKM
      (fun s => (K_pointwise_le s).2.2.1) (fun s hs => (K_pointwise_strict hs).2.2.1) hnoncent
  · exact integral_lt_of_strict_off_zero hBKM hRLD
      (fun s => (K_pointwise_le s).2.2.2) (fun s hs => (K_pointwise_strict hs).2.2.2.1) hnoncent

/-- **Exact Centralizer Characterization:**
    `∫ K_eq dμ = ∫ K_BKM dμ` if and only if `μ ({0}ᶜ) = 0` (`y ∈ M_ω`). -/
theorem spectral_measure_eq_bkm_iff_centralizer {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hkms : Integrable (fun s => Real.exp (-s)) μ) :
    (∫ s, K_eq s ∂μ) = (∫ s, K_BKM s ∂μ) ↔ μ ({(0 : ℝ)}ᶜ) = 0 := by
  constructor
  · intro heq
    by_contra hne
    rcases spectral_measure_strict_domination hkms hne with ⟨h1, h2, _⟩
    linarith
  · intro hzero
    apply integral_congr_ae
    filter_upwards [ae_iff.mpr hzero] with s hs
    have hs0 : s = 0 := Set.mem_singleton_iff.mp hs
    subst hs0
    simp [K_eq, K_BKM]

/-! ### General Non-Equilibrium Profile-Independent Spectral-Measure Deficit & Pareto Floor -/

/-- **General Non-Equilibrium Spectral-Measure Deficit Lower Bound (No Spectral Gap Needed):**
    For any KMS-finite Borel measure `μ` on `ℝ`, any non-negative mean clock energy `μ_clk ≥ 0`,
    and any measurable non-equilibrium clock kernel `K_P` satisfying `0 ≤ K_P s ≤ K_BKM s` and
    the pointwise harmonic-divergence deficit bound
    `K_BKM s - K_P s ≥ K_BKM s * (cOmega s / (μ_clk + |s| / 2) ^ 2)`:
    the integrated spectral-measure deficit obeys
    `∫ (K_BKM s - K_P s) ∂μ ≥ ∫ K_BKM s * (cOmega s / (μ_clk + |s| / 2) ^ 2) ∂μ`. -/
theorem spectral_measure_deficit_lower_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hkms : Integrable (fun s => Real.exp (-s)) μ)
    {μ_clk : ℝ} (hμ : 0 ≤ μ_clk)
    {K_P : ℝ → ℝ} (hKP_meas : Measurable K_P)
    (hKP_nonneg : ∀ s, 0 ≤ K_P s) (hKP_le : ∀ s, K_P s ≤ K_BKM s)
    (hdef : ∀ s, K_BKM s * (cOmega s / (μ_clk + |s| / 2) ^ 2) ≤ K_BKM s - K_P s) :
    Integrable (fun s => K_BKM s * (cOmega s / (μ_clk + |s| / 2) ^ 2)) μ ∧
    Integrable (fun s => K_BKM s - K_P s) μ ∧
    (∫ s, K_BKM s * (cOmega s / (μ_clk + |s| / 2) ^ 2) ∂μ) ≤
      (∫ s, (K_BKM s - K_P s) ∂μ) := by
  have hBKM : Integrable K_BKM μ := (integrable_kernels_of_kms_finite hkms).2.2.1
  have hdiff_int : Integrable (fun s => K_BKM s - K_P s) μ := by
    refine hBKM.mono' (measurable_K_BKM.sub hKP_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hKP_le s))]
    linarith [hKP_nonneg s]
  have hrhs_meas : Measurable (fun s => K_BKM s * (cOmega s / (μ_clk + |s| / 2) ^ 2)) := by
    have hden : Measurable (fun s : ℝ => (μ_clk + |s| / 2) ^ 2) :=
      ((continuous_const.add (continuous_abs.div_const 2)).pow 2).measurable
    exact measurable_K_BKM.mul (measurable_cOmega.div hden)
  have hrhs_int : Integrable (fun s => K_BKM s * (cOmega s / (μ_clk + |s| / 2) ^ 2)) μ := by
    refine hBKM.mono' hrhs_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
    have hfrac_nonneg : 0 ≤ cOmega s / (μ_clk + |s| / 2) ^ 2 :=
      div_nonneg (cOmega_nonneg s) (sq_nonneg _)
    have hfrac_le_one : cOmega s / (μ_clk + |s| / 2) ^ 2 ≤ 1 := by
      by_cases hs : s = 0
      · simp [cOmega, hs]
      · have hpos : 0 < (μ_clk + |s| / 2) ^ 2 := by
          have habs : 0 < |s| := abs_pos.mpr hs
          positivity
        rw [div_le_one hpos]
        have h1 : cOmega s ≤ (|s| / 2) ^ 2 := cOmega_le_sq_div_four s
        have h2 : (|s| / 2) ^ 2 ≤ (μ_clk + |s| / 2) ^ 2 := by
          have habs : 0 ≤ |s| / 2 := by positivity
          nlinarith
        exact le_trans h1 h2
    have hprod_nonneg : 0 ≤ K_BKM s * (cOmega s / (μ_clk + |s| / 2) ^ 2) :=
      mul_nonneg (le_of_lt (K_BKM_pos s)) hfrac_nonneg
    rw [Real.norm_of_nonneg hprod_nonneg]
    calc K_BKM s * (cOmega s / (μ_clk + |s| / 2) ^ 2)
        ≤ K_BKM s * 1 := mul_le_mul_of_nonneg_left hfrac_le_one (le_of_lt (K_BKM_pos s))
      _ = K_BKM s := mul_one _
  exact ⟨hrhs_int, hdiff_int, integral_mono hrhs_int hdiff_int hdef⟩

/-- **Explicit Spectral-Cutoff Deficit Lower Bound on `[-Λ, Λ]`:**
    For any spectral cutoff `Λ > 0`, restricting the integral to `Set.Icc (-Λ) Λ` yields the
    explicit non-asymptotic lower bound
    `(∫ s in Set.Icc (-Λ) Λ, K_BKM s * cOmega s ∂μ) / (μ_clk + Λ / 2)² ≤ ∫ (K_BKM - K_P) ∂μ`,
    with strictly positive numerator whenever `μ (Set.Icc (-Λ) Λ \ {0}) ≠ 0`. -/
theorem spectral_measure_cutoff_deficit_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hkms : Integrable (fun s => Real.exp (-s)) μ)
    {μ_clk Λ : ℝ} (hμ : 0 ≤ μ_clk) (hΛ : 0 < Λ)
    {K_P : ℝ → ℝ} (hKP_meas : Measurable K_P)
    (hKP_nonneg : ∀ s, 0 ≤ K_P s) (hKP_le : ∀ s, K_P s ≤ K_BKM s)
    (hdef : ∀ s, K_BKM s * (cOmega s / (μ_clk + |s| / 2) ^ 2) ≤ K_BKM s - K_P s) :
    (∫ s in Set.Icc (-Λ) Λ, K_BKM s * cOmega s ∂μ) / (μ_clk + Λ / 2) ^ 2 ≤
      (∫ s, (K_BKM s - K_P s) ∂μ) := by
  rcases spectral_measure_deficit_lower_bound hkms hμ hKP_meas hKP_nonneg hKP_le hdef with
    ⟨hfull_int, hdiff_int, hfull_le⟩
  have hBKM : Integrable K_BKM μ := (integrable_kernels_of_kms_finite hkms).2.2.1
  have hden_pos : 0 < (μ_clk + Λ / 2) ^ 2 := by positivity
  -- Integrability of K_BKM s * cOmega s on [-Λ, Λ] (bounded by (Λ/2)^2 * K_BKM s)
  have hcut_int : IntegrableOn (fun s => K_BKM s * cOmega s) (Set.Icc (-Λ) Λ) μ := by
    refine (hBKM.integrableOn.const_mul ((Λ / 2) ^ 2)).mono'
      (measurable_K_BKM.mul measurable_cOmega).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have habs : |s| ≤ Λ := abs_le.mpr hs
    have hc : cOmega s ≤ (Λ / 2) ^ 2 := by
      have h1 := cOmega_le_sq_div_four s
      have h2 : (|s| / 2) ^ 2 ≤ (Λ / 2) ^ 2 := by nlinarith [abs_nonneg s]
      exact le_trans h1 h2
    rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (K_BKM_pos s)) (cOmega_nonneg s))]
    calc K_BKM s * cOmega s ≤ K_BKM s * (Λ / 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hc (le_of_lt (K_BKM_pos s))
      _ = (Λ / 2) ^ 2 * K_BKM s := mul_comm _ _
  -- Step 1: On [-Λ, Λ], (K_BKM s * cOmega s) / (μ_clk + Λ/2)^2 ≤ K_BKM s * (cOmega s / (μ_clk + |s|/2)^2)
  have hset_le :
      (∫ s in Set.Icc (-Λ) Λ, K_BKM s * cOmega s ∂μ) / (μ_clk + Λ / 2) ^ 2 ≤
      (∫ s in Set.Icc (-Λ) Λ, K_BKM s * (cOmega s / (μ_clk + |s| / 2) ^ 2) ∂μ) := by
    rw [← integral_div]
    refine setIntegral_mono_on (hcut_int.div_const _) hfull_int.integrableOn measurableSet_Icc ?_
    intro s hs
    have habs : |s| ≤ Λ := abs_le.mpr hs
    have hnum_nn : 0 ≤ K_BKM s * cOmega s :=
      mul_nonneg (le_of_lt (K_BKM_pos s)) (cOmega_nonneg s)
    by_cases hs0 : s = 0
    · simp [cOmega, hs0]
    · have hd1 : 0 < (μ_clk + |s| / 2) ^ 2 := by
        have : 0 < |s| := abs_pos.mpr hs0
        positivity
      have hd_le : (μ_clk + |s| / 2) ^ 2 ≤ (μ_clk + Λ / 2) ^ 2 := by
        nlinarith [abs_nonneg s]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left hnum_nn hd1 hd_le
  -- Step 2: Set integral on [-Λ, Λ] ≤ full integral over ℝ (nonnegative integrand)
  have hsub_full :
      (∫ s in Set.Icc (-Λ) Λ, K_BKM s * (cOmega s / (μ_clk + |s| / 2) ^ 2) ∂μ) ≤
      (∫ s, K_BKM s * (cOmega s / (μ_clk + |s| / 2) ^ 2) ∂μ) := by
    refine setIntegral_le_integral hfull_int (Filter.Eventually.of_forall fun s => ?_)
    exact mul_nonneg (le_of_lt (K_BKM_pos s)) (div_nonneg (cOmega_nonneg s) (sq_nonneg _))
  exact le_trans (le_trans hset_le hsub_full) hfull_le

/-- Positivity of the cutoff spectral constant `∫_{[-Λ, Λ]} K_BKM(s) c(s) dμ(s) > 0`
    whenever `μ (Set.Icc (-Λ) Λ \ {0}) ≠ 0`. -/
theorem cutoff_constant_pos {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hkms : Integrable (fun s => Real.exp (-s)) μ)
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hsupp : μ (Set.Icc (-Λ) Λ \ {(0 : ℝ)}) ≠ 0) :
    0 < ∫ s in Set.Icc (-Λ) Λ, K_BKM s * cOmega s ∂μ := by
  have hBKM : Integrable K_BKM μ := (integrable_kernels_of_kms_finite hkms).2.2.1
  have hcut_int : Integrable (fun s => K_BKM s * cOmega s) (μ.restrict (Set.Icc (-Λ) Λ)) := by
    refine (hBKM.integrableOn.const_mul ((Λ / 2) ^ 2)).mono'
      (measurable_K_BKM.mul measurable_cOmega).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have habs : |s| ≤ Λ := abs_le.mpr hs
    have hc : cOmega s ≤ (Λ / 2) ^ 2 := by
      have h1 := cOmega_le_sq_div_four s
      have h2 : (|s| / 2) ^ 2 ≤ (Λ / 2) ^ 2 := by nlinarith [abs_nonneg s]
      exact le_trans h1 h2
    rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (K_BKM_pos s)) (cOmega_nonneg s))]
    calc K_BKM s * cOmega s ≤ K_BKM s * (Λ / 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hc (le_of_lt (K_BKM_pos s))
      _ = (Λ / 2) ^ 2 * K_BKM s := mul_comm _ _
  have hnn : 0 ≤ᵐ[μ.restrict (Set.Icc (-Λ) Λ)] (fun s => K_BKM s * cOmega s) :=
    Filter.Eventually.of_forall fun s => mul_nonneg (le_of_lt (K_BKM_pos s)) (cOmega_nonneg s)
  rw [integral_pos_iff_support_of_nonneg_ae hnn hcut_int]
  have hsub : Set.Icc (-Λ) Λ \ {(0 : ℝ)} ⊆ Function.support (fun s => K_BKM s * cOmega s) := by
    intro s hs
    have hs0 : s ≠ 0 := fun h => hs.2 (Set.mem_singleton_iff.mpr h)
    exact ne_of_gt (mul_pos (K_BKM_pos s) (cOmega_pos_of_ne_zero hs0))
  have hmeas_eq : μ.restrict (Set.Icc (-Λ) Λ) (Set.Icc (-Λ) Λ \ {(0 : ℝ)}) =
      μ (Set.Icc (-Λ) Λ \ {(0 : ℝ)}) := by
    rw [Measure.restrict_apply (measurableSet_Icc.diff (measurableSet_singleton 0))]
    have hinter : (Set.Icc (-Λ) Λ \ {(0 : ℝ)}) ∩ Set.Icc (-Λ) Λ = Set.Icc (-Λ) Λ \ {(0 : ℝ)} :=
      Set.inter_eq_left.mpr Set.sdiff_subset
    rw [hinter]
  calc (0 : ENNReal) < μ (Set.Icc (-Λ) Λ \ {(0 : ℝ)}) := pos_iff_ne_zero.mpr hsupp
    _ = μ.restrict (Set.Icc (-Λ) Λ) (Set.Icc (-Λ) Λ \ {(0 : ℝ)}) := hmeas_eq.symm
    _ ≤ μ.restrict (Set.Icc (-Λ) Λ) (Function.support (fun s => K_BKM s * cOmega s)) :=
        measure_mono hsub

/-- **General Type III₁ Spectral-Measure Minimax Pareto Floor:**
    Combines `spectral_measure_cutoff_deficit_bound` with the geometric distortion
    `ε_geom = μ_clk / S₀` to prove the exact cube-root Pareto floor
    `C_Λ / S₀² ≤ (max (μ_clk / S₀ + Λ / (2 S₀)) ε_tot)³`
    for EVERY KMS-finite modular spectral measure `μ` (no spectral gap or finite-dimensional
    truncation required!). -/
theorem spectral_measure_minimax_balance {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hkms : Integrable (fun s => Real.exp (-s)) μ)
    {μ_clk Λ S0 : ℝ} (hμ : 0 ≤ μ_clk) (hΛ : 0 < Λ) (hS0 : 0 < S0)
    (hBKM_pos : 0 < ∫ s, K_BKM s ∂μ)
    {K_P : ℝ → ℝ} (hKP_meas : Measurable K_P)
    (hKP_nonneg : ∀ s, 0 ≤ K_P s) (hKP_le : ∀ s, K_P s ≤ K_BKM s)
    (hdef : ∀ s, K_BKM s * (cOmega s / (μ_clk + |s| / 2) ^ 2) ≤ K_BKM s - K_P s) :
    let gBKM := ∫ s, K_BKM s ∂μ
    let C_Λ := (∫ s in Set.Icc (-Λ) Λ, K_BKM s * cOmega s ∂μ) / gBKM
    let ε_tot := (∫ s, (K_BKM s - K_P s) ∂μ) / gBKM
    let M := max (μ_clk / S0 + Λ / (2 * S0)) ε_tot
    C_Λ / S0 ^ 2 ≤ M ^ 3 := by
  intro gBKM C_Λ ε_tot M
  have hcut := spectral_measure_cutoff_deficit_bound hkms hμ hΛ hKP_meas hKP_nonneg hKP_le hdef
  have hden_pos : 0 < (μ_clk + Λ / 2) ^ 2 := by positivity
  -- Divide hcut by gBKM > 0: C_Λ / (μ_clk + Λ / 2)^2 ≤ ε_tot
  have hrel : C_Λ / (μ_clk + Λ / 2) ^ 2 ≤ ε_tot := by
    dsimp only [C_Λ, ε_tot]
    rw [div_div, mul_comm gBKM, ← div_div]
    exact div_le_div_of_nonneg_right hcut (le_of_lt hBKM_pos)
  have hC_nn : 0 ≤ C_Λ := by
    dsimp only [C_Λ]
    apply div_nonneg _ (le_of_lt hBKM_pos)
    exact integral_nonneg fun s => mul_nonneg (le_of_lt (K_BKM_pos s)) (cOmega_nonneg s)
  have h1 : C_Λ ≤ (μ_clk + Λ / 2) ^ 2 * ε_tot := by
    have := (div_le_iff₀ hden_pos).mp hrel
    linarith
  have hS0sq : 0 < S0 ^ 2 := sq_pos_of_pos hS0
  have h2 : C_Λ / S0 ^ 2 ≤ (μ_clk / S0 + Λ / (2 * S0)) ^ 2 * ε_tot := by
    have heq : (μ_clk / S0 + Λ / (2 * S0)) ^ 2 * ε_tot =
        ((μ_clk + Λ / 2) ^ 2 * ε_tot) / S0 ^ 2 := by
      field_simp [ne_of_gt hS0]
    rw [heq]
    exact div_le_div_of_nonneg_right h1 (le_of_lt hS0sq)
  have hM1 : μ_clk / S0 + Λ / (2 * S0) ≤ M := le_max_left _ _
  have hM2 : ε_tot ≤ M := le_max_right _ _
  have hA_nn : 0 ≤ μ_clk / S0 + Λ / (2 * S0) := by positivity
  have hE_nn : 0 ≤ ε_tot := by
    dsimp only [ε_tot]
    apply div_nonneg _ (le_of_lt hBKM_pos)
    exact integral_nonneg fun s => sub_nonneg.mpr (hKP_le s)
  have hM_nn : 0 ≤ M := le_trans hA_nn hM1
  have h3 : (μ_clk / S0 + Λ / (2 * S0)) ^ 2 * ε_tot ≤ M ^ 3 := by
    have hsq : (μ_clk / S0 + Λ / (2 * S0)) ^ 2 ≤ M ^ 2 := by nlinarith
    have hmul : (μ_clk / S0 + Λ / (2 * S0)) ^ 2 * ε_tot ≤ M ^ 2 * M :=
      mul_le_mul hsq hM2 hE_nn (sq_nonneg M)
    linarith [show M ^ 2 * M = M ^ 3 by ring]
  exact le_trans h2 h3

end CLPWInfoGeom.SpectralTransfer
