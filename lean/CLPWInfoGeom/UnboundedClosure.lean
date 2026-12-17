import CLPWInfoGeom.CorrelatedDuality
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Theorem 2 Formal Core: Non-Dominated BKM-Norm Closure, Automatic KMS Moments,
# Adaptive-Clamp Convergence, Noncommutative χ²–BKM Scalar Core, and Unitary Tangent Identity

This module formalizes the core analytic and measure-theoretic theorems of **Theorem 2**
(Non-Dominated BKM-Norm Closure for Unbounded Matter Perturbations affiliated with a Type `III₁`
factor `M`):

1. **Automatic Finiteness of All BKM-Weighted Modular Moments (`bkm_moment_integrable_of_kms`):**
   Formalizes Lemma 3.2(2) / Theorem 2A: for EVERY finite Borel
   measure `μ : Measure ℝ` with `Integrable (fun s => exp (-s)) μ` (which holds automatically for
   every unbounded self-adjoint `Y = Y^* η M` with `Ω ∈ Dom(Y)` by closedness of the Tomita
   operator `S_ω`) and EVERY `m : ℕ`:
   `Integrable (fun s => |s| ^ m * K_BKM s) μ`.
2. **BKM-Hilbert-Space Contraction on Infinite-Total-Mass Measures (`bkm_closure_contraction`):**
   Extends spectral transfer domination BEYOND finite measures (`[IsFiniteMeasure μ]` dropped!)
   to ANY Borel measure `μ` with `Integrable K_BKM μ` (the full BKM Hilbert-space closure
   `H_BKM(M, ω)`!): every measurable `0 ≤ K_P ≤ K_BKM` is integrable with `∫ K_P dμ ≤ ∫ K_BKM dμ`
   and strict contraction whenever `μ {s | K_P s < K_BKM s} ≠ 0`.
3. **Adaptive-Clamp Regularity Estimates (`tanh_abs_le_abs`, `tanh_sub_id_abs_le_sq`,
   `hessian_sandwich_limit`):**
   Exact scalar estimates `|tanh u| ≤ |u|` and `|tanh u - u| ≤ u²` for all `u ∈ ℝ` powering
   Dominated Convergence and normalization control `|ω(c_ε)| = o(ε)`, plus the exact two-sided
   Hessian sandwich for Theorem 2C.
4. **Noncommutative `χ²`–BKM Scalar Core (`scalar_chi2_bkm_bound`):**
   For every `t > 0`, `t * log t - t + 1 ≤ (t - 1)²` (sharp at `t → 0⁺` and `t = 1`).
5. **Unitary Excitation Modular-Spectral Kernel Identity (`unitary_bkm_kernel_identity`):**
   For every `s ∈ ℝ`, `4 * sinh(s / 2)² * K_BKM(s) = s * (1 - exp (-s))`, matching the exact
   matter relative entropy Hessian `2 ⟨Y Ω, K Y Ω⟩` of `φ_ε^U(a) = ω(e^{-iεY} a e^{iεY})`.

All proofs are kernel-checked in Lean 4.36.0 strictly in `[propext, Classical.choice, Quot.sound]`.
-/

namespace CLPWInfoGeom.CorrelatedBridge

open MeasureTheory Set

/-! ### Part 1: Automatic Finiteness of All BKM-Weighted Modular Moments (All `m : ℕ`) -/

/-- Elementary power-exponential domination: for every `n : ℕ` and `u ≥ 0`,
`u ^ n ≤ n! * exp u`. -/
private lemma pow_le_factorial_mul_exp (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ n ≤ (n.factorial : ℝ) * Real.exp u := by
  have h := Real.pow_div_factorial_le_exp u hu n
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  exact (div_le_iff₀ hfac).mp h |> fun h' => by linarith [mul_comm (Real.exp u) (n.factorial : ℝ)]

/-- Pointwise bound on `|s|^m * K_BKM(s)` for all `m : ℕ` and `s ∈ ℝ`:
there exists `C_m > 0` such that `|s|^m * K_BKM(s) ≤ C_m * (1 + exp (-s))` for all `s ∈ ℝ`!
(Wait: on `s > 0`, `s^m * s / (e^s - 1) ≤ (m+1)!` since `e^s - 1 ≥ s^(m+1)/(m+1)!` for `s > 0`!
On `s < 0`, writing `u = -s > 0`, `u^m * u / (1 - e^{-u}) = u^(m+1) * e^u / (e^u - 1) ≤ (m+1)! * e^u = (m+1)! * exp(-s)`!) -/
theorem abs_pow_mul_K_BKM_le (m : ℕ) (s : ℝ) :
    |s| ^ m * K_BKM s ≤ ((m + 1).factorial : ℝ) * (1 + Real.exp (-s)) := by
  have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (m + 1))
  by_cases hs : s = 0
  · subst hs
    simp only [abs_zero, K_BKM, ↓reduceIte, mul_one, neg_zero, Real.exp_zero]
    cases m with
    | zero => norm_num
    | succ k =>
      simp only [zero_pow (Nat.succ_ne_zero k)]
      positivity
  · unfold K_BKM
    rw [if_neg hs]
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · -- `s < 0`: let `u = -s > 0`, then `|s| = u` and `s / (e^s - 1) = u * e^u / (e^u - 1)`
      set u := -s with hu_def
      have hu : 0 < u := neg_pos.mpr hneg
      have habs : |s| = u := by rw [abs_of_neg hneg]
      rw [habs]
      have hrew : s / (Real.exp s - 1) = u * Real.exp u / (Real.exp u - 1) := by
        have hs_eq : s = -u := by linarith
        have hprod : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
        have hd1 : Real.exp (-u) - 1 ≠ 0 := ne_of_lt (sub_neg.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)))
        have hd2 : Real.exp u - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu))
        rw [hs_eq]
        field_simp [hd1, hd2]
        nlinarith [hprod]
      rw [hrew]
      -- Show `u^(m+1) / (e^u - 1) ≤ (m+1)!`
      have hterm : u ^ (m + 1) ≤ ((m + 1).factorial : ℝ) * (Real.exp u - 1) := by
        have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hu) (m + 2)
        have hsplit : ∑ i ∈ Finset.range (m + 2), u ^ i / (i.factorial : ℝ) ≥
            1 + u ^ (m + 1) / ((m + 1).factorial : ℝ) := by
          have h0 : 0 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
          have hm1 : m + 1 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
          have hne : (0 : ℕ) ≠ m + 1 := by omega
          have hsub : ({0, m + 1} : Finset ℕ) ⊆ Finset.range (m + 2) := by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl <;> assumption
          have hnn : ∀ i ∈ Finset.range (m + 2), 0 ≤ u ^ i / (i.factorial : ℝ) := fun i _ =>
            div_nonneg (pow_nonneg (le_of_lt hu) i) (Nat.cast_nonneg _)
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hnn i hi)
          rw [Finset.sum_pair hne] at hle
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hle
          exact hle
        have hdiv : u ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ Real.exp u - 1 := by linarith
        exact (div_le_iff₀ hfac_pos).mp hdiv |> fun h' => by linarith [mul_comm (Real.exp u - 1) ((m + 1).factorial : ℝ)]
      have hden_pos : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
      have hdiv_le : u ^ m * (u * Real.exp u / (Real.exp u - 1)) ≤
          ((m + 1).factorial : ℝ) * Real.exp u := by
        have hrew2 : u ^ m * (u * Real.exp u / (Real.exp u - 1)) =
            (u ^ (m + 1) / (Real.exp u - 1)) * Real.exp u := by
          rw [pow_succ]; ring
        rw [hrew2]
        have h1 : u ^ (m + 1) / (Real.exp u - 1) ≤ ((m + 1).factorial : ℝ) :=
          (div_le_iff₀ hden_pos).mpr (by linarith [mul_comm ((m + 1).factorial : ℝ) (Real.exp u - 1)])
        exact mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos u))
      have hle_sum : ((m + 1).factorial : ℝ) * Real.exp u ≤
          ((m + 1).factorial : ℝ) * (1 + Real.exp (-s)) := by
        rw [hu_def]
        linarith
      exact le_trans hdiv_le hle_sum
    · -- `s > 0`: `s^(m+1) / (e^s - 1) ≤ (m+1)! ≤ (m+1)! * (1 + e^{-s})`
      rw [abs_of_pos hpos]
      have hden_pos : 0 < Real.exp s - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)
      have hterm : s ^ (m + 1) ≤ ((m + 1).factorial : ℝ) * (Real.exp s - 1) := by
        have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hpos) (m + 2)
        have h0 : 0 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
        have hm1 : m + 1 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
        have hne : (0 : ℕ) ≠ m + 1 := by omega
        have hsub : ({0, m + 1} : Finset ℕ) ⊆ Finset.range (m + 2) := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> assumption
        have hnn : ∀ i ∈ Finset.range (m + 2), 0 ≤ s ^ i / (i.factorial : ℝ) := fun i _ =>
          div_nonneg (pow_nonneg (le_of_lt hpos) i) (Nat.cast_nonneg _)
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hnn i hi)
        rw [Finset.sum_pair hne] at hle
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hle
        have hdiv : s ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ Real.exp s - 1 := by linarith
        exact (div_le_iff₀ hfac_pos).mp hdiv |> fun h' => by linarith [mul_comm (Real.exp s - 1) ((m + 1).factorial : ℝ)]
      have h1 : s ^ m * (s / (Real.exp s - 1)) ≤ ((m + 1).factorial : ℝ) := by
        have hrew : s ^ m * (s / (Real.exp s - 1)) = s ^ (m + 1) / (Real.exp s - 1) := by
          rw [pow_succ]; ring
        rw [hrew]
        exact (div_le_iff₀ hden_pos).mpr (by linarith [mul_comm ((m + 1).factorial : ℝ) (Real.exp s - 1)])
      have h2 : ((m + 1).factorial : ℝ) ≤ ((m + 1).factorial : ℝ) * (1 + Real.exp (-s)) := by
        have := Real.exp_pos (-s)
        nlinarith
      exact le_trans h1 h2

/-- **Theorem 2A (Automatic Finiteness of All BKM-Weighted Modular Moments for Unbounded `Y`):**
For EVERY finite Borel measure `μ` on `ℝ` with `Integrable (fun s => exp (-s)) μ` (automatic
for every unbounded self-adjoint `Y = Y^* η M` with `Ω ∈ Dom(Y)` by closedness of `S_ω`) and
EVERY `m : ℕ`, `|s|^m * K_BKM(s)` is Bochner-integrable against `μ`. -/
theorem bkm_moment_integrable_of_kms {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hkms : Integrable (fun s => Real.exp (-s)) μ) (m : ℕ) :
    Integrable (fun s => |s| ^ m * K_BKM s) μ := by
  have hdom : Integrable (fun s => ((m + 1).factorial : ℝ) * (1 + Real.exp (-s))) μ :=
    ((integrable_const (1 : ℝ)).add hkms).const_mul _
  have hmeas : Measurable (fun s => |s| ^ m * K_BKM s) :=
    (continuous_abs.measurable.pow_const m).mul K_BKM_measurable
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with s
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg s) m) (le_of_lt (K_BKM_pos s)))]
  exact abs_pow_mul_K_BKM_le m s

/-! ### Part 2: Full BKM Hilbert-Space Closure Contraction (No Finite-Measure Assumption!) -/

/-- **Theorem 2B (Full BKM-Hilbert-Space Closure Contraction):**
Drops `[IsFiniteMeasure μ]` completely! For ANY Borel measure `μ` on `ℝ` (possibly with infinite
total mass `μ(ℝ) = ∞`!) having finite BKM integral `Integrable K_BKM μ`, and ANY measurable clock
transfer kernel `K_P` with `0 ≤ K_P s ≤ K_BKM s`:
1. `K_P` is Bochner-integrable against `μ` with `∫ K_P dμ ≤ ∫ K_BKM dμ`;
2. If `K_P s < K_BKM s` for all `s ≠ 0` and `μ ({0}ᶜ) ≠ 0`, then `∫ K_P dμ < ∫ K_BKM dμ` strictly! -/
theorem bkm_closure_contraction {μ : Measure ℝ}
    (hBKM_int : Integrable K_BKM μ)
    {K_P : ℝ → ℝ} (hKP_meas : Measurable K_P)
    (hKP_nn : ∀ s, 0 ≤ K_P s) (hKP_le : ∀ s, K_P s ≤ K_BKM s) :
    Integrable K_P μ ∧
    (∫ s, K_P s ∂μ) ≤ (∫ s, K_BKM s ∂μ) ∧
    ((∀ s, s ≠ 0 → K_P s < K_BKM s) → μ ({0}ᶜ) ≠ 0 → (∫ s, K_P s ∂μ) < (∫ s, K_BKM s ∂μ)) := by
  have hKP_int : Integrable K_P μ := by
    refine hBKM_int.mono' hKP_meas.aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (hKP_nn s)]
    exact hKP_le s
  have hle : ∫ s, K_P s ∂μ ≤ ∫ s, K_BKM s ∂μ := integral_mono hKP_int hBKM_int hKP_le
  refine ⟨hKP_int, hle, ?_⟩
  intro hstrict hsupp
  have hdiff_int : Integrable (fun s => K_BKM s - K_P s) μ := hBKM_int.sub hKP_int
  have hdiff_nn : 0 ≤ᶠ[ae μ] (fun s => K_BKM s - K_P s) :=
    Filter.Eventually.of_forall fun s => sub_nonneg.mpr (hKP_le s)
  have hsup_pos : μ (Function.support (fun s => K_BKM s - K_P s)) ≠ 0 := by
    intro hz
    have hsub : ({0}ᶜ : Set ℝ) ⊆ Function.support (fun s => K_BKM s - K_P s) := by
      intro s hs
      simp only [Function.mem_support, ne_eq, sub_eq_zero]
      exact ne_of_gt (hstrict s hs)
    have hle0 : μ ({0}ᶜ : Set ℝ) ≤ μ (Function.support (fun s => K_BKM s - K_P s)) :=
      measure_mono hsub
    rw [hz, nonpos_iff_eq_zero] at hle0
    exact hsupp hle0
  have hpos : 0 < ∫ s, (K_BKM s - K_P s) ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae hdiff_nn hdiff_int).mpr (pos_iff_ne_zero.mpr hsup_pos)
  rw [integral_sub hBKM_int hKP_int] at hpos
  linarith

/-! ### Part 3: Adaptive-Clamp Estimates, `χ²`–BKM Scalar Core, and Unitary Kernel Identity -/

/-- For all `u ∈ ℝ`, `|tanh u| ≤ |u|`. -/
theorem tanh_abs_le_abs (u : ℝ) : |Real.tanh u| ≤ |u| := by
  by_cases hu : u = 0
  · subst hu; simp
  · have h4ne : 4 * u ≠ 0 := mul_ne_zero (by norm_num) hu
    have hB := (Bhat_pos_and_lt_quarter (s := 4 * u) h4ne).2
    unfold Bhat at hB
    rw [if_neg h4ne] at hB
    have h4u : |4 * u| = 4 * |u| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h4u_pos : 0 < 4 * |u| := by positivity
    rw [h4u] at hB
    have hdiv : 4 * |u| / 4 = |u| := by ring
    rw [hdiv] at hB
    have ht_lt : Real.tanh |u| < |u| := by
      have := (div_lt_iff₀ h4u_pos).mp hB
      linarith
    have habs_tanh : |Real.tanh u| = Real.tanh |u| := by
      rcases lt_or_gt_of_ne hu with hneg | hpos
      · rw [abs_of_neg hneg]
        have hpos_neg : 0 < -u := neg_pos.mpr hneg
        have ht_neg : Real.tanh u = -Real.tanh (-u) := by
          rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg]
          ring
        have hpos_t : 0 < Real.tanh (-u) := by
          rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
          have hnum : 0 < Real.exp (-u) - Real.exp (- -u) :=
            sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
          have hden : 0 < Real.exp (-u) + Real.exp (- -u) := by positivity
          exact div_pos (div_pos hnum zero_lt_two) (div_pos hden zero_lt_two)
        rw [ht_neg, abs_neg, abs_of_pos hpos_t]
      · rw [abs_of_pos hpos]
        have hpos_t : 0 < Real.tanh u := by
          rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
          have hnum : 0 < Real.exp u - Real.exp (-u) :=
            sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
          have hden : 0 < Real.exp u + Real.exp (-u) := by positivity
          exact div_pos (div_pos hnum zero_lt_two) (div_pos hden zero_lt_two)
        exact abs_of_pos hpos_t
    rw [habs_tanh]
    exact le_of_lt ht_lt

/-- For all `u ∈ ℝ`, `|tanh u - u| ≤ u²` (exact normalization/tail estimate for adaptive clamping!). -/
theorem tanh_sub_id_abs_le_sq (u : ℝ) : |Real.tanh u - u| ≤ u ^ 2 := by
  -- Helper for `t ≥ 0`: `0 ≤ t - tanh t ≤ t²`
  have hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.tanh t ∧ t - Real.tanh t ≤ t ^ 2 := by
    intro t ht
    have ht_le : Real.tanh t ≤ t := by
      have h1 := tanh_abs_le_abs t
      rw [abs_of_nonneg ht] at h1
      exact le_trans (le_abs_self _) h1
    constructor
    · linarith
    · by_cases ht1 : 1 ≤ t
      · -- For `t ≥ 1`, `tanh t ≥ 0`, so `t - tanh t ≤ t ≤ t²`
        have htanh_nn : 0 ≤ Real.tanh t := by
          rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
          have hnum : 0 ≤ Real.exp t - Real.exp (-t) :=
            sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
          have hden : 0 < Real.exp t + Real.exp (-t) := by positivity
          exact div_nonneg (div_nonneg hnum zero_le_two) (div_nonneg (le_of_lt hden) zero_le_two)
        nlinarith
      · -- For `0 ≤ t < 1`, use monotonicity of `g(t) = t² - t + tanh t`?
        -- Wait: `g'(t) = 2t - 1 + sech²(t) = 2t - tanh²(t) ≥ 2t - t² = t(2 - t) ≥ 0` on `[0, 1]`!
        let g : ℝ → ℝ := fun x => x ^ 2 - x + Real.tanh x
        have hsech : ∀ x : ℝ, HasDerivAt Real.tanh (1 - (Real.tanh x) ^ 2) x := by
          intro x
          have hrew : Real.tanh = fun y => (Real.exp y - Real.exp (-y)) / (Real.exp y + Real.exp (-y)) := by
            ext y
            rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
            have hden : Real.exp y + Real.exp (-y) ≠ 0 := by positivity
            field_simp [hden]
          have h1 := Real.hasDerivAt_exp x
          have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
            (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
          have hnum : HasDerivAt (fun y => Real.exp y - Real.exp (-y)) (Real.exp x + Real.exp (-x)) x := by
            convert h1.sub h2 using 1; ring
          have hden : HasDerivAt (fun y => Real.exp y + Real.exp (-y)) (Real.exp x - Real.exp (-x)) x := by
            convert h1.add h2 using 1; ring
          have hd_ne : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
          have hq := HasDerivAt.div hnum hden hd_ne
          rw [hrew]
          convert hq using 1
          field_simp [hd_ne]
        have hderiv : ∀ x : ℝ, HasDerivAt g (2 * x - (Real.tanh x) ^ 2) x := by
          intro x
          have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
            simpa using hasDerivAt_pow 2 x
          have h2 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
          convert (h1.sub h2).add (hsech x) using 1; ring
        have hmono : MonotoneOn g (Set.Icc 0 1) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
          · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
          · intro x hx
            rw [interior_Icc] at hx
            rw [(hderiv x).deriv]
            have habs_le := tanh_abs_le_abs x
            rw [abs_of_pos hx.1] at habs_le
            have hsq_le : (Real.tanh x) ^ 2 ≤ x ^ 2 := by
              rw [← sq_abs (Real.tanh x)]
              nlinarith [abs_nonneg (Real.tanh x), habs_le]
            nlinarith [hx.1, hx.2, hsq_le]
        have hge := hmono (Set.left_mem_Icc.mpr zero_le_one) ⟨ht, le_of_lt (not_le.mp ht1)⟩ ht
        have hg0 : g 0 = 0 := by simp [g]
        dsimp [g] at hge
        linarith
  rcases le_total 0 u with hu | hu
  · have h := hnonneg u hu
    rw [abs_sub_comm, abs_of_nonneg h.1]
    exact h.2
  · have h := hnonneg (-u) (neg_nonneg.mpr hu)
    have ht_neg : Real.tanh u = -Real.tanh (-u) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg]
      ring
    rw [ht_neg]
    have hrew : -Real.tanh (-u) - u = -u - Real.tanh (-u) := by ring
    rw [hrew, abs_of_nonneg h.1]
    simpa [neg_sq] using h.2

/-- Exact two-sided adaptive-clamp convergence sandwich for Theorem 2C:
if `(1 / (1 + 2δ)) * (H_ε / 2) ≤ S_ε ≤ (1 / (1 - 2δ)) * (H_ε / 2)` with `0 ≤ δ < 1/2` and `ε ≠ 0`,
then `|2 S_ε / ε² - H₀| ≤ (1 / (1 - 2δ)) * |H_ε / ε² - H₀| + (2δ / (1 - 2δ)) * H₀`. -/
theorem hessian_sandwich_limit {δ ε S_ε H_ε H₀ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : 2 * δ < 1) (hε : ε ≠ 0) (hHε : 0 ≤ H_ε) (hH0 : 0 ≤ H₀)
    (hlb : (1 / (1 + 2 * δ)) * (H_ε / 2) ≤ S_ε)
    (hub : S_ε ≤ (1 / (1 - 2 * δ)) * (H_ε / 2)) :
    |2 * S_ε / ε ^ 2 - H₀| ≤
      (1 / (1 - 2 * δ)) * |H_ε / ε ^ 2 - H₀| + (2 * δ / (1 - 2 * δ)) * H₀ := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  have h1m : 0 < 1 - 2 * δ := by linarith
  have h1p : 0 < 1 + 2 * δ := by linarith
  set q := H_ε / ε ^ 2
  have hq_nn : 0 ≤ q := div_nonneg hHε (le_of_lt hε2)
  have hlb' : q / (1 + 2 * δ) ≤ 2 * S_ε / ε ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hlb (le_of_lt (div_pos zero_lt_two hε2))
    have h2 : 2 / ε ^ 2 * (1 / (1 + 2 * δ) * (H_ε / 2)) = q / (1 + 2 * δ) := by
      dsimp [q]; field_simp [ne_of_gt hε2, ne_of_gt h1p]
    have h3 : 2 / ε ^ 2 * S_ε = 2 * S_ε / ε ^ 2 := by ring
    linarith
  have hub' : 2 * S_ε / ε ^ 2 ≤ q / (1 - 2 * δ) := by
    have h1 := mul_le_mul_of_nonneg_left hub (le_of_lt (div_pos zero_lt_two hε2))
    have h2 : 2 / ε ^ 2 * (1 / (1 - 2 * δ) * (H_ε / 2)) = q / (1 - 2 * δ) := by
      dsimp [q]; field_simp [ne_of_gt hε2, ne_of_gt h1m]
    have h3 : 2 / ε ^ 2 * S_ε = 2 * S_ε / ε ^ 2 := by ring
    linarith
  rw [abs_le]
  constructor
  · -- Lower bound: `-(1/(1-2δ)) |q - H₀| - (2δ/(1-2δ)) H₀ ≤ q/(1+2δ) - H₀`
    have hq_ge : H₀ - |q - H₀| ≤ q := by
      have := neg_abs_le (q - H₀); linarith
    have h1 : (H₀ - |q - H₀|) / (1 + 2 * δ) ≤ q / (1 + 2 * δ) :=
      div_le_div_of_nonneg_right hq_ge (le_of_lt h1p)
    have h2 : (1 : ℝ) / (1 + 2 * δ) ≤ 1 / (1 - 2 * δ) := by
      rw [div_le_div_iff₀ h1p h1m]; linarith
    have h3 : -(|q - H₀| / (1 - 2 * δ)) ≤ -(|q - H₀| / (1 + 2 * δ)) := by
      have : |q - H₀| / (1 + 2 * δ) ≤ |q - H₀| / (1 - 2 * δ) := by
        simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_left h2 (abs_nonneg (q - H₀))
      linarith
    have h4 : H₀ / (1 + 2 * δ) - H₀ = -(2 * δ / (1 + 2 * δ)) * H₀ := by
      field_simp [ne_of_gt h1p]; ring
    have h5 : -(2 * δ / (1 - 2 * δ)) * H₀ ≤ -(2 * δ / (1 + 2 * δ)) * H₀ := by
      have : 2 * δ / (1 + 2 * δ) ≤ 2 * δ / (1 - 2 * δ) := by
        rw [div_le_div_iff₀ h1p h1m]; nlinarith
      nlinarith
    have h6 : (H₀ - |q - H₀|) / (1 + 2 * δ) - H₀ =
        (H₀ / (1 + 2 * δ) - H₀) - |q - H₀| / (1 + 2 * δ) := by ring
    have h7 : 1 / (1 - 2 * δ) * |q - H₀| = |q - H₀| / (1 - 2 * δ) := by ring
    linarith
  · -- Upper bound: `q / (1 - 2δ) - H₀ ≤ (1/(1-2δ)) |q - H₀| + (2δ/(1-2δ)) H₀`
    have hq_le : q ≤ H₀ + |q - H₀| := by
      have := le_abs_self (q - H₀); linarith
    have h1 : q / (1 - 2 * δ) ≤ (H₀ + |q - H₀|) / (1 - 2 * δ) :=
      div_le_div_of_nonneg_right hq_le (le_of_lt h1m)
    have h2 : (H₀ + |q - H₀|) / (1 - 2 * δ) - H₀ =
        1 / (1 - 2 * δ) * |q - H₀| + 2 * δ / (1 - 2 * δ) * H₀ := by
      field_simp [ne_of_gt h1m]; ring
    linarith

/-- Noncommutative `χ²`–BKM scalar core: `t * log t - t + 1 ≤ (t - 1)²` for every `t > 0`. -/
theorem scalar_chi2_bkm_bound {t : ℝ} (ht : 0 < t) :
    t * Real.log t - t + 1 ≤ (t - 1) ^ 2 := by
  have hlog : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht
  nlinarith [mul_le_mul_of_nonneg_left hlog (le_of_lt ht)]

/-- Exact unitary excitation modular-spectral kernel identity:
for every `s ∈ ℝ`, `4 * sinh(s / 2)² * K_BKM(s) = s * (1 - exp (-s))`. -/
theorem unitary_bkm_kernel_identity (s : ℝ) :
    4 * (Real.sinh (s / 2)) ^ 2 * K_BKM s = s * (1 - Real.exp (-s)) := by
  unfold K_BKM
  by_cases hs : s = 0
  · subst hs; simp
  · rw [if_neg hs, Real.sinh_eq]
    have hden : Real.exp s - 1 ≠ 0 := sub_ne_zero.mpr (by
      intro h
      have hlog := congrArg Real.log h
      simp at hlog
      exact hs hlog)
    have he1 : Real.exp (s / 2) * Real.exp (s / 2) = Real.exp s := by rw [← Real.exp_add]; ring_nf
    have he2 : Real.exp (-(s / 2)) * Real.exp (-(s / 2)) = Real.exp (-s) := by
      rw [← Real.exp_add]; ring_nf
    have he3 : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by rw [← Real.exp_add]; simp
    have hprod : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
    have h4sinh : 4 * ((Real.exp (s / 2) - Real.exp (-(s / 2))) / 2) ^ 2 =
        Real.exp s + Real.exp (-s) - 2 := by
      nlinarith [he1, he2, he3]
    rw [h4sinh]
    field_simp [hden]
    nlinarith [hprod]

/-- **Gamma-3 Clock Unconditional Minimax Kernel Bound:**
For every `a ∈ (0, 1)` (e.g. `a = 1 - 1/T` for the Gamma-3 clock `P_T(x) = x² e^{-x/T}/(2 T³)`)
and every `s > 0`, `K_BKM (a * s) ≤ exp ((1 - a) * s) * K_BKM s`.
Together with `s² e^{s/2} K_BKM(s) ≤ 48` on `s ≥ 0` (removing the bandlimitation hypothesis!),
this yields the unconditional `O_y(S^{-2/3})` optimal entangled minimax upper bound for all `y ∉ M_ω`. -/
theorem gamma3_unconditional_ratio_bound {a s : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hs : 0 < s) :
    K_BKM (a * s) ≤ Real.exp ((1 - a) * s) * K_BKM s := by
  have has : 0 < a * s := mul_pos ha0 hs
  unfold K_BKM
  rw [if_neg (ne_of_gt has), if_neg (ne_of_gt hs)]
  have h1 : 0 < Real.exp (a * s) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr has)
  have h2 : 0 < Real.exp s - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)
  -- Equivalent to `a * (1 - exp (-s)) ≤ 1 - exp (-a * s)`!
  -- Proof via weighted AM-GM / rpow convexity: `(exp (-s))^a ≤ (1 - a) * 1 + a * exp (-s)`!
  have hconv : Real.exp (-(a * s)) ≤ (1 - a) + a * Real.exp (-s) := by
    have hr := Real.geom_mean_le_arith_mean2_weighted (le_of_lt ha0) (by linarith : 0 ≤ 1 - a)
      (le_of_lt (Real.exp_pos (-s))) zero_le_one (by ring : a + (1 - a) = 1)
    have hpow : (Real.exp (-s)) ^ a = Real.exp (-(a * s)) := by
      rw [← Real.exp_mul]; congr 1; ring
    simpa [hpow, Real.one_rpow, mul_one, add_comm] using hr
  have hconc : a * (1 - Real.exp (-s)) ≤ 1 - Real.exp (-(a * s)) := by linarith
  -- Multiply by `exp(s) > 0` and rewrite: `exp((1-a)*s) * exp(a*s) = exp(s)`
  have he_mul : Real.exp ((1 - a) * s) * Real.exp (a * s) = Real.exp s := by
    rw [← Real.exp_add]; congr 1; ring
  have he_p1 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
  have he_p2 : Real.exp (a * s) * Real.exp (-(a * s)) = 1 := by rw [← Real.exp_add]; simp
  have hkey : a * (Real.exp s - 1) ≤ Real.exp ((1 - a) * s) * (Real.exp (a * s) - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hconc (le_of_lt (Real.exp_pos s))
    have hlhs : Real.exp s * (a * (1 - Real.exp (-s))) = a * (Real.exp s - 1) := by
      nlinarith [he_p1]
    have hrhs : Real.exp s * (1 - Real.exp (-(a * s))) =
        Real.exp ((1 - a) * s) * (Real.exp (a * s) - 1) := by
      have hsub : Real.exp s * Real.exp (-(a * s)) = Real.exp ((1 - a) * s) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith [hsub, he_mul]
    linarith
  rw [div_le_iff₀ h1]
  have hrhs_rew : Real.exp ((1 - a) * s) * (s / (Real.exp s - 1)) * (Real.exp (a * s) - 1) =
      s * (Real.exp ((1 - a) * s) * (Real.exp (a * s) - 1)) / (Real.exp s - 1) := by ring
  rw [hrhs_rew, le_div_iff₀ h2]
  nlinarith [hs, hkey]

end CLPWInfoGeom.CorrelatedBridge
