import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import CLPWInfoGeom.FiniteHierarchy
import CLPWInfoGeom.MeasureTransfer
import CLPWInfoGeom.CorrelatedDuality

/-!
# Intrinsic CLPW Generalized-Entropy-Deficit Frontier in Type III₁ → II₁ Observer Algebras

This module formalizes the scalar and `MeasureTheory.Measure` Bochner-integral theorems
underlying the native Chandrasekaran–Longo–Penington–Witten (CLPW) generalized-entropy-deficit
trade-off law, in which both the gravitational cost
`ΔS(P) = S_max - S_τ(Φ₀) = D_KL(P ‖ P_eq) = ∫₀^∞ P(x) (ln P(x) + x) dx`
(with empty de Sitter Gibbs clock `P_eq(x) = e^{-x} 1_{x≥0}`) and the second-order
distinguishability departures `(ε_P, Δ_P^opt)` live intrinsically inside the finite observer
algebra `M̂ = e₊(M ⋊_σ ℝ)e₊`, with no external horizon-size parameter `S_hor`.

## Main Theorems

1. **Gibbs Nonnegativity and Exponential-Projection Cost (`kl_gibbs_nonneg`,
   `phi_nonneg_and_strictMonoOn`):**
   Pointwise `p ln(p/q) - p + q ≥ 0` (`p ≥ 0, q > 0`), and `φ(E) := E - 1 - ln E ≥ 0` is
   strictly increasing on `[1, ∞)` with `φ(E) = 0 ↔ E = 1`.
2. **Automatic Finite Energy & Measure-Theoretic Pythagorean Bound
   (`clpw_auto_finite_energy_and_linear_bound`, `clpw_deficit_ge_phi_mean`):**
   For any probability density `P ≥ 0` on `ℝ₊` with integrable CLPW entropy-deficit integrand
   `x ↦ P(x) (ln P(x) + x)`:
   - `x ↦ x P(x)` is automatically integrable on `[0, ∞)`, with `t E_C ≤ ΔS(P) - ln(1 - t)`
     for every `t ∈ (0, 1)` (in particular `E_C ≤ 2 (ΔS(P) + ln 2)`), and
   - `φ(E_C) = E_C - 1 - ln E_C ≤ ΔS(P)` whenever `E_C > 0`.
3. **Sharp Three-Term Elementary Lambert-W₋₁ Energy Ceiling (`elem_lambert_energy_ceiling`):**
   Setting `E_*(Δ) := 1 + Δ + ln(1 + Δ + √(2Δ))`, we prove `φ(E_*(Δ)) ≥ Δ` for all `Δ ≥ 0`,
   hence `φ(E) ≤ Δ → E ≤ E_*(Δ)` for all `E > 0, Δ ≥ 0` (exact at `Δ = 0` and asymptotically
   exact to `o(1)` as `Δ → ∞`).
4. **Exact Near-Empty-de Sitter Kernel Pinning (`binary_kl_pinsker`, `clpw_tail_pinning_scalar`,
   `clpw_tail_pinning_measure`, `clpw_near_ds_pinsker_pinning`):**
   For every probability density `P` on `[0, ∞)` and `s > 0`:
   `K_P(s) ≤ K̃_P(s) ≤ (e^{-s} + ∫_s^∞ P(u) du) / 2`,
   together with the exact binary Pinsker bound `2(p - q)² ≤ d_KL(p ‖ q)` (`p, q ∈ (0, 1)`),
   pinning `K_P(s) / e^{-s} ≤ K̃_P(s) / e^{-s} ≤ 1 + e^s √(ΔS / 8)`.
5. **Universal Non-Asymptotic CLPW Entropy-Deficit Frontier (`clpw_frontier_fixed_budget`,
   `clpw_frontier_target_precision_log_shift`, `clpw_measure_frontier_integrated`,
   `clpw_constructive_log_shift_upper`):**
   Universal lower bounds at fixed `ΔS ≤ Δ` and target departure `≤ ε` (with the exact
   `- (1/2) ln(1/ε)` subleading logarithmic shift), integrated over arbitrary KMS-finite
   modular spectral measures `μ` on `ℝ`, paired with the matching constructive upper-envelope
   scaling for Gamma-3 and compact `sin²` clocks.

All proofs are kernel-checked in Lean 4.36.0 strictly in `[propext, Classical.choice, Quot.sound]`.
-/

namespace CLPWInfoGeom.CLPWFrontier

open MeasureTheory Set

/-- Exponential-projection KL cost `φ(E) := E - 1 - ln E` (`D_KL(Exp(1/E) ‖ Exp(1))`). -/
noncomputable def phi (E : ℝ) : ℝ := E - 1 - Real.log E

/-- Sharp three-term elementary upper bound on `-W_{-1}(-e^{-(1+Δ)})`:
`E_*(Δ) := 1 + Δ + ln(1 + Δ + √(2Δ))`. -/
noncomputable def E_star (Δ : ℝ) : ℝ := 1 + Δ + Real.log (1 + Δ + Real.sqrt (2 * Δ))

/-- Pointwise non-negative KL integrand `p ln(p/q) - p + q` (equal to `q` at `p = 0`). -/
noncomputable def klIntegrand (p q : ℝ) : ℝ :=
  if p = 0 then q else p * Real.log (p / q) - p + q

/-- Binary KL divergence `d_KL(p ‖ q) = p ln(p/q) + (1-p) ln((1-p)/(1-q))`. -/
noncomputable def binaryKL (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- Extended logarithmic mean `L(a, b) = (a - b) / (ln a - ln b)` (`a` if `a = b`, `0` if `a ≤ 0` or `b ≤ 0`). -/
noncomputable def logMeanExt (a b : ℝ) : ℝ :=
  if a ≤ 0 ∨ b ≤ 0 then 0
  else if a = b then a
  else (a - b) / (Real.log a - Real.log b)

/-- Harmonic-logarithmic transfer density `Φ(a, b) = a b / L(a, b)` (`0` if `a ≤ 0` or `b ≤ 0`). -/
noncomputable def transferDensity (a b : ℝ) : ℝ :=
  if a ≤ 0 ∨ b ≤ 0 then 0 else a * b / logMeanExt a b

/-! ### Part 1: Gibbs Nonnegativity and Exponential-Projection Cost `φ(E)` -/

/-- Elementary inequality `Real.log u ≤ u - 1` for `u > 0`, with strict inequality for `u ≠ 1`. -/
lemma log_le_sub_one_strict {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ u - 1 ∧ (Real.log u = u - 1 ↔ u = 1) := by
  constructor
  · exact Real.log_le_sub_one_of_pos hu
  · constructor
    · intro h
      by_contra hne
      have hlt : Real.log u < u - 1 := Real.log_lt_sub_one_of_pos hu hne
      linarith
    · intro h
      rw [h, Real.log_one]
      ring

/-- Pointwise Gibbs nonnegativity: `0 ≤ p ln(p/q) - p + q` for `p ≥ 0, q > 0`, with equality
iff `p = q`. -/
theorem kl_gibbs_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    0 ≤ klIntegrand p q ∧ (klIntegrand p q = 0 ↔ p = q) := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [klIntegrand, ↓reduceIte]
    exact ⟨le_of_lt hq, ⟨fun h => absurd h (ne_of_gt hq), fun h => absurd h (ne_of_lt hq)⟩⟩
  · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have hqp_pos : 0 < q / p := div_pos hq hp_pos
    have hlog := log_le_sub_one_strict hqp_pos
    have hneg : Real.log (p / q) = -Real.log (q / p) := by
      rw [Real.log_div (ne_of_gt hp_pos) (ne_of_gt hq),
          Real.log_div (ne_of_gt hq) (ne_of_gt hp_pos)]
      ring
    simp only [klIntegrand, hp0, ↓reduceIte]
    have hge : 0 ≤ p * Real.log (p / q) - p + q := by
      rw [hneg]
      have h1 : p * Real.log (q / p) ≤ p * (q / p - 1) :=
        mul_le_mul_of_nonneg_left hlog.1 (le_of_lt hp_pos)
      have h2 : p * (q / p - 1) = q - p := by field_simp
      linarith
    refine ⟨hge, ?_⟩
    constructor
    · intro heq
      have hlog_eq : Real.log (q / p) = q / p - 1 := by
        rw [hneg] at heq
        have h1 : p * Real.log (q / p) = q - p := by linarith
        have h2 : p * (q / p - 1) = q - p := by field_simp
        have h3 : p * Real.log (q / p) = p * (q / p - 1) := by linarith
        exact mul_left_cancel₀ (ne_of_gt hp_pos) h3
      have hdiv1 : q / p = 1 := hlog.2.mp hlog_eq
      have hqp : q = p := (div_eq_one_iff_eq (ne_of_gt hp_pos)).mp hdiv1
      exact hqp.symm
    · intro heq
      subst heq
      rw [div_self (ne_of_gt hp_pos), Real.log_one]
      ring

/-- Properties of `φ(E) = E - 1 - ln E`: non-negative on `(0, ∞)`, vanishes iff `E = 1`,
and strictly increasing on `[1, ∞)`. -/
theorem phi_nonneg_and_strictMonoOn :
    (∀ E : ℝ, 0 < E → 0 ≤ phi E ∧ (phi E = 0 ↔ E = 1)) ∧
    StrictMonoOn phi (Set.Ici 1) := by
  constructor
  · intro E hE
    have hlog := log_le_sub_one_strict hE
    refine ⟨by unfold phi; linarith [hlog.1], ?_⟩
    unfold phi
    constructor
    · intro h
      exact hlog.2.mp (by linarith)
    · intro h
      rw [h, Real.log_one]
      ring
  · apply strictMonoOn_of_deriv_pos (convex_Ici 1)
    · intro x hx
      have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp hx))
      have hd : HasDerivAt phi (1 - x⁻¹) x := by
        unfold phi
        have h1 : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
        have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
        exact h1.sub h2
      exact hd.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx1 : 1 < x := Set.mem_Ioi.mp hx
      have hx0 : 0 < x := lt_trans zero_lt_one hx1
      have hd : HasDerivAt phi (1 - x⁻¹) x := by
        unfold phi
        have h1 : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
        have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log (ne_of_gt hx0)
        exact h1.sub h2
      rw [hd.deriv]
      have hinv : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx1
      linarith

/-! ### Part 2: Measure-Theoretic Automatic Finite Energy and Pythagorean Identity -/

/-- Pointwise exponential density `Q_a(x) = a e^{-a x}` integrates to `1` on `[0, ∞)` for `a > 0`. -/
lemma integral_exp_density_Ici {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => a * Real.exp (-a * x)) (Ici 0) volume ∧
    ∫ x in Ici (0 : ℝ), a * Real.exp (-a * x) = 1 := by
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0
  have hint_ici : IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Ici 0) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hint
  have hint_a : IntegrableOn (fun x : ℝ => a * Real.exp (-a * x)) (Ici 0) volume :=
    hint_ici.const_mul a
  refine ⟨hint_a, ?_⟩
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi, MeasureTheory.integral_const_mul]
  have hval : ∫ x in Ioi (0 : ℝ), Real.exp (-a * x) = 1 / a := by
    have h := integral_exp_mul_Ioi (by linarith : -a < 0) 0
    simp only [mul_zero, Real.exp_zero] at h
    rw [h]
    field_simp [ne_of_gt ha]
  rw [hval]
  field_simp [ne_of_gt ha]

/-- **Automatic Finite Mean Clock Energy & Linear Ceiling from Finite CLPW Entropy Deficit:**
For any nonnegative Borel density `P` on `[0, ∞)` with `∫₀^∞ P = 1` and integrable CLPW
entropy-deficit integrand `x ↦ P(x) (ln P(x) + x)` on `[0, ∞)`:
1. For every `t ∈ (0, 1)`, `x ↦ x * P(x)` is automatically integrable on `[0, ∞)` (no prior
   finite-mean hypothesis is required!), and
2. `t * ∫₀^∞ x P(x) dx ≤ ∫₀^∞ P(x) (ln P(x) + x) dx - ln(1 - t)`.
In particular (`t = 1/2`), `E_C(P) ≤ 2 (ΔS(P) + ln 2) < ∞`. -/
theorem clpw_auto_finite_energy_and_linear_bound
    {P : ℝ → ℝ}
    (hP_meas : AEStronglyMeasurable P (volume.restrict (Ici (0 : ℝ))))
    (hP_nn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ P x)
    (hP_int : IntegrableOn P (Ici 0) volume)
    (hP_norm : ∫ x in Ici (0 : ℝ), P x = 1)
    (hDS_int : IntegrableOn (fun x => P x * (Real.log (P x) + x)) (Ici 0) volume)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    IntegrableOn (fun x => x * P x) (Ici 0) volume ∧
    t * (∫ x in Ici (0 : ℝ), x * P x) ≤
      (∫ x in Ici (0 : ℝ), P x * (Real.log (P x) + x)) - Real.log (1 - t) := by
  set a : ℝ := 1 - t
  have ha : 0 < a := by linarith
  have hQa := integral_exp_density_Ici ha
  set g : ℝ → ℝ := fun x =>
    P x * (Real.log (P x) + x) - P x + a * Real.exp (-a * x) - Real.log a * P x
  have hg_int : IntegrableOn g (Ici 0) volume := by
    exact ((hDS_int.sub hP_int).add hQa.1).sub (hP_int.const_mul (Real.log a))
  -- Pointwise domination: 0 ≤ t * x * P(x) ≤ g(x) for all x ≥ 0
  have hpt : ∀ x ∈ Ici (0 : ℝ), 0 ≤ t * (x * P x) ∧ t * (x * P x) ≤ g x := by
    intro x hx
    have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
    have hpx : 0 ≤ P x := hP_nn x hx
    have hq_pos : 0 < a * Real.exp (-a * x) := mul_pos ha (Real.exp_pos _)
    have hgibbs := (kl_gibbs_nonneg hpx hq_pos).1
    refine ⟨by positivity, ?_⟩
    by_cases hp0 : P x = 0
    · simp only [g, hp0, mul_zero, zero_mul, sub_zero, zero_add]
      positivity
    · have hp_pos : 0 < P x := lt_of_le_of_ne hpx (Ne.symm hp0)
      simp only [klIntegrand, hp0, ↓reduceIte] at hgibbs
      have hlog_div : Real.log (P x / (a * Real.exp (-a * x))) =
          Real.log (P x) - Real.log a + a * x := by
        rw [Real.log_div (ne_of_gt hp_pos) (ne_of_gt hq_pos),
            Real.log_mul (ne_of_gt ha) (ne_of_gt (Real.exp_pos _)),
            Real.log_exp]
        ring
      rw [hlog_div] at hgibbs
      have hident : g x - t * (x * P x) =
          P x * (Real.log (P x) - Real.log a + a * x) - P x + a * Real.exp (-a * x) := by
        simp only [g, a]
        ring
      linarith
  have htXP_meas : AEStronglyMeasurable (fun x => t * (x * P x)) (volume.restrict (Ici (0 : ℝ))) :=
    ((measurable_id.aestronglyMeasurable.mul hP_meas).const_mul t)
  have htXP_int : IntegrableOn (fun x => t * (x * P x)) (Ici 0) volume := by
    apply Integrable.mono' hg_int htXP_meas
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    rw [Real.norm_of_nonneg (hpt x hx).1]
    exact (hpt x hx).2
  have hXP_int : IntegrableOn (fun x => x * P x) (Ici 0) volume := by
    have h := htXP_int.const_mul t⁻¹
    have heq : (fun x => t⁻¹ * (t * (x * P x))) = (fun x => x * P x) := by
      funext x; field_simp [ne_of_gt ht0]
    rwa [heq] at h
  refine ⟨hXP_int, ?_⟩
  have hle : ∫ x in Ici (0 : ℝ), t * (x * P x) ≤ ∫ x in Ici (0 : ℝ), g x := by
    apply MeasureTheory.integral_mono_ae htXP_int hg_int
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    exact (hpt x hx).2
  rw [MeasureTheory.integral_const_mul] at hle
  have hg_eval : ∫ x in Ici (0 : ℝ), g x =
      (∫ x in Ici (0 : ℝ), P x * (Real.log (P x) + x)) - Real.log a := by
    have h1 : IntegrableOn (fun x => P x * (Real.log (P x) + x) - P x) (Ici 0) volume :=
      hDS_int.sub hP_int
    have h2 : IntegrableOn (fun x => P x * (Real.log (P x) + x) - P x + a * Real.exp (-a * x))
        (Ici 0) volume := h1.add hQa.1
    change ∫ x in Ici (0 : ℝ),
        (P x * (Real.log (P x) + x) - P x + a * Real.exp (-a * x) - Real.log a * P x) = _
    rw [MeasureTheory.integral_sub h2 (hP_int.const_mul (Real.log a)),
        MeasureTheory.integral_add h1 hQa.1,
        MeasureTheory.integral_sub hDS_int hP_int,
        hQa.2,
        MeasureTheory.integral_const_mul,
        hP_norm]
    ring
  rw [hg_eval] at hle
  exact hle

/-- **Measure-Theoretic CLPW Pythagorean Lower Bound (`φ(E_C) ≤ ΔS(P)`):**
For any probability density `P` on `[0, ∞)` with integrable CLPW entropy-deficit integrand
and positive mean clock energy `E_C = ∫₀^∞ x P(x) dx > 0`,
`E_C - 1 - ln E_C ≤ ΔS(P) = ∫₀^∞ P(x) (ln P(x) + x) dx`. -/
theorem clpw_deficit_ge_phi_mean
    {P : ℝ → ℝ}
    (hP_nn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ P x)
    (hP_int : IntegrableOn P (Ici 0) volume)
    (hP_norm : ∫ x in Ici (0 : ℝ), P x = 1)
    (hXP_int : IntegrableOn (fun x => x * P x) (Ici 0) volume)
    (hDS_int : IntegrableOn (fun x => P x * (Real.log (P x) + x)) (Ici 0) volume)
    (hEC_pos : 0 < ∫ x in Ici (0 : ℝ), x * P x) :
    phi (∫ x in Ici (0 : ℝ), x * P x) ≤
      ∫ x in Ici (0 : ℝ), P x * (Real.log (P x) + x) := by
  set E : ℝ := ∫ x in Ici (0 : ℝ), x * P x
  set a : ℝ := E⁻¹
  have ha : 0 < a := inv_pos.mpr hEC_pos
  have hQa := integral_exp_density_Ici ha
  set h : ℝ → ℝ := fun x =>
    P x * (Real.log (P x) + x) - (1 - a) * (x * P x) - Real.log a * P x - P x + a * Real.exp (-a * x)
  have hh_int : IntegrableOn h (Ici 0) volume := by
    exact (((hDS_int.sub (hXP_int.const_mul (1 - a))).sub (hP_int.const_mul (Real.log a))).sub hP_int).add hQa.1
  have hh_nn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ h x := by
    intro x hx
    have hpx : 0 ≤ P x := hP_nn x hx
    have hq_pos : 0 < a * Real.exp (-a * x) := mul_pos ha (Real.exp_pos _)
    have hgibbs := (kl_gibbs_nonneg hpx hq_pos).1
    by_cases hp0 : P x = 0
    · simp only [h, hp0, mul_zero, zero_mul, sub_zero, zero_add]
      positivity
    · have hp_pos : 0 < P x := lt_of_le_of_ne hpx (Ne.symm hp0)
      simp only [klIntegrand, hp0, ↓reduceIte] at hgibbs
      have hlog_div : Real.log (P x / (a * Real.exp (-a * x))) =
          Real.log (P x) - Real.log a + a * x := by
        rw [Real.log_div (ne_of_gt hp_pos) (ne_of_gt hq_pos),
            Real.log_mul (ne_of_gt ha) (ne_of_gt (Real.exp_pos _)),
            Real.log_exp]
        ring
      rw [hlog_div] at hgibbs
      have hident : h x =
          P x * (Real.log (P x) - Real.log a + a * x) - P x + a * Real.exp (-a * x) := by
        simp only [h]
        ring
      linarith
  have hint_nn : 0 ≤ ∫ x in Ici (0 : ℝ), h x := by
    apply MeasureTheory.setIntegral_nonneg measurableSet_Ici
    exact fun x hx => hh_nn x hx
  have hh_eval : ∫ x in Ici (0 : ℝ), h x =
      (∫ x in Ici (0 : ℝ), P x * (Real.log (P x) + x)) - phi E := by
    have h1 : IntegrableOn (fun x => P x * (Real.log (P x) + x) - (1 - a) * (x * P x)) (Ici 0) volume :=
      hDS_int.sub (hXP_int.const_mul (1 - a))
    have h2 : IntegrableOn (fun x => P x * (Real.log (P x) + x) - (1 - a) * (x * P x) - Real.log a * P x)
        (Ici 0) volume := h1.sub (hP_int.const_mul (Real.log a))
    have h3 : IntegrableOn (fun x => P x * (Real.log (P x) + x) - (1 - a) * (x * P x) - Real.log a * P x - P x)
        (Ici 0) volume := h2.sub hP_int
    change ∫ x in Ici (0 : ℝ),
        (P x * (Real.log (P x) + x) - (1 - a) * (x * P x) - Real.log a * P x - P x +
          a * Real.exp (-a * x)) = _
    rw [MeasureTheory.integral_add h3 hQa.1,
        MeasureTheory.integral_sub h2 hP_int,
        MeasureTheory.integral_sub h1 (hP_int.const_mul (Real.log a)),
        MeasureTheory.integral_sub hDS_int (hXP_int.const_mul (1 - a)),
        hQa.2,
        MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul,
        hP_norm]
    change (∫ x in Ici (0 : ℝ), P x * (Real.log (P x) + x)) - (1 - a) * E - Real.log a * 1 - 1 + 1 =
      (∫ x in Ici (0 : ℝ), P x * (Real.log (P x) + x)) - phi E
    have haE : a * E = 1 := inv_mul_cancel₀ (ne_of_gt hEC_pos)
    have hloga : Real.log a = -Real.log E := Real.log_inv E
    unfold phi
    rw [hloga]
    nlinarith [haE]
  linarith

/-! ### Part 3: Sharp Three-Term Elementary Lambert-W₋₁ Energy Ceiling -/

/-- **Sharp Three-Term Elementary Lambert-W₋₁ Upper Bound:**
For every `Δ ≥ 0`, `E_*(Δ) := 1 + Δ + ln(1 + Δ + √(2Δ))` obeys:
1. `E_*(0) = 1` and `1 ≤ E_*(Δ)`,
2. `Δ ≤ φ(E_*(Δ))`, and
3. Every `E > 0` with `φ(E) ≤ Δ` satisfies `E ≤ E_*(Δ)`. -/
theorem elem_lambert_energy_ceiling {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    E_star 0 = 1 ∧
    1 ≤ E_star Δ ∧
    Δ ≤ phi (E_star Δ) ∧
    (∀ E : ℝ, 0 < E → phi E ≤ Δ → E ≤ E_star Δ) := by
  have hE0 : E_star 0 = 1 := by
    unfold E_star
    simp
  set s : ℝ := Real.sqrt (2 * Δ)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 2 * Δ := Real.sq_sqrt (by linarith)
  have harg_ge1 : 1 ≤ 1 + Δ + s := by linarith
  have harg_pos : 0 < 1 + Δ + s := by linarith
  have hlog_nn : 0 ≤ Real.log (1 + Δ + s) := Real.log_nonneg harg_ge1
  have hE_ge1 : 1 ≤ E_star Δ := by
    unfold E_star
    linarith
  -- Key Taylor bound: 1 + s + s^2 / 2 ≤ exp s
  have hexp_ge : 1 + Δ + s ≤ Real.exp s := by
    have hsum := Real.sum_le_exp_of_nonneg hs_nn 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, Nat.factorial, Nat.cast_one, div_one] at hsum
    have hfac : (1 : ℝ) + s + s ^ 2 / 2 ≤ Real.exp s := by
      simpa using hsum
    linarith [hs_sq]
  have hlog_le_s : Real.log (1 + Δ + s) ≤ s := by
    have h := Real.log_le_log harg_pos hexp_ge
    rwa [Real.log_exp] at h
  have hE_def : E_star Δ = 1 + Δ + Real.log (1 + Δ + s) := rfl
  have hE_le : E_star Δ ≤ 1 + Δ + s := by linarith [hE_def, hlog_le_s]
  have hE_pos : 0 < E_star Δ := lt_of_lt_of_le zero_lt_one hE_ge1
  have hlogE_le : Real.log (E_star Δ) ≤ Real.log (1 + Δ + s) :=
    Real.log_le_log hE_pos hE_le
  have hphi_ge : Δ ≤ phi (E_star Δ) := by
    unfold phi
    linarith [hE_def, hlogE_le]
  refine ⟨hE0, hE_ge1, hphi_ge, ?_⟩
  intro E hE hphiE
  by_cases hE1 : E ≤ 1
  · linarith
  · push Not at hE1
    by_contra hgt
    push Not at hgt
    have hmono := phi_nonneg_and_strictMonoOn.2
    have hlt := hmono (Set.mem_Ici.mpr hE_ge1) (Set.mem_Ici.mpr (le_of_lt hE1)) hgt
    linarith

/-! ### Part 4: Binary Pinsker Inequality and Exact Near-Empty-de Sitter Kernel Pinning -/

/-- **Exact Binary Pinsker Inequality:**
For all `p, q ∈ (0, 1)`, `2 (p - q)² ≤ p ln(p/q) + (1-p) ln((1-p)/(1-q))`. -/
theorem binary_kl_pinsker {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤ binaryKL p q := by
  let f : ℝ → ℝ := fun x => binaryKL x q - 2 * (x - q) ^ 2
  let f' : ℝ → ℝ := fun x => Real.log (x / q) - Real.log ((1 - x) / (1 - q)) - 4 * (x - q)
  have hf_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hd_sub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
    have hd_div1 : HasDerivAt (fun y : ℝ => y / q) (1 / q) x :=
      (hasDerivAt_id' x).div_const q
    have hd_log1 : HasDerivAt (fun y : ℝ => Real.log (y / q)) ((1 / q) / (x / q)) x :=
      hd_div1.log (ne_of_gt (div_pos hx0 hq0))
    have h1 : HasDerivAt (fun y : ℝ => y * Real.log (y / q))
        (1 * Real.log (x / q) + x * ((1 / q) / (x / q))) x :=
      (hasDerivAt_id' x).mul hd_log1
    have hd_div2 : HasDerivAt (fun y : ℝ => (1 - y) / (1 - q)) (-1 / (1 - q)) x :=
      hd_sub.div_const (1 - q)
    have hd_log2 : HasDerivAt (fun y : ℝ => Real.log ((1 - y) / (1 - q)))
        ((-1 / (1 - q)) / ((1 - x) / (1 - q))) x :=
      hd_div2.log (ne_of_gt (div_pos hx1 (by linarith)))
    have h2 : HasDerivAt (fun y : ℝ => (1 - y) * Real.log ((1 - y) / (1 - q)))
        ((-1) * Real.log ((1 - x) / (1 - q)) + (1 - x) * ((-1 / (1 - q)) / ((1 - x) / (1 - q)))) x :=
      hd_sub.mul hd_log2
    have h3 : HasDerivAt (fun y : ℝ => 2 * (y - q) ^ 2) (4 * (x - q)) x := by
      have hd_sq : HasDerivAt (fun y : ℝ => (y - q) ^ 2) (2 * (x - q) ^ (2 - 1) * 1) x :=
        ((hasDerivAt_id' x).sub_const q).pow 2
      have h := hd_sq.const_mul 2
      have hval : 2 * (2 * (x - q) ^ (2 - 1) * 1) = 4 * (x - q) := by ring
      rwa [hval] at h
    have hcomb := (h1.add h2).sub h3
    have hval : 1 * Real.log (x / q) + x * (1 / q / (x / q)) +
        ((-1) * Real.log ((1 - x) / (1 - q)) + (1 - x) * (-1 / (1 - q) / ((1 - x) / (1 - q)))) -
        4 * (x - q) = f' x := by
      simp only [f']
      have hx_ne : x ≠ 0 := ne_of_gt hx0
      have h1x_ne : 1 - x ≠ 0 := ne_of_gt hx1
      have hq_ne : q ≠ 0 := ne_of_gt hq0
      have h1q_ne : 1 - q ≠ 0 := ne_of_gt (by linarith)
      field_simp
      ring
    rwa [hval] at hcomb
  have hf'_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f' (x⁻¹ + (1 - x)⁻¹ - 4) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hd_sub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
    have h1 : HasDerivAt (fun y : ℝ => Real.log (y / q)) ((1 / q) / (x / q)) x :=
      ((hasDerivAt_id' x).div_const q).log (ne_of_gt (div_pos hx0 hq0))
    have h2 : HasDerivAt (fun y : ℝ => Real.log ((1 - y) / (1 - q)))
        ((-1 / (1 - q)) / ((1 - x) / (1 - q))) x :=
      (hd_sub.div_const (1 - q)).log (ne_of_gt (div_pos hx1 (by linarith)))
    have h3 : HasDerivAt (fun y : ℝ => 4 * (y - q)) 4 x := by
      have h := ((hasDerivAt_id' x).sub_const q).const_mul 4
      have hv : (4 : ℝ) * 1 = 4 := by ring
      rwa [hv] at h
    have hcomb := (h1.sub h2).sub h3
    have hval : 1 / q / (x / q) - -1 / (1 - q) / ((1 - x) / (1 - q)) - 4 =
        x⁻¹ + (1 - x)⁻¹ - 4 := by
      have hx_ne : x ≠ 0 := ne_of_gt hx0
      have h1x_ne : 1 - x ≠ 0 := ne_of_gt hx1
      have hq_ne : q ≠ 0 := ne_of_gt hq0
      have h1q_ne : 1 - q ≠ 0 := ne_of_gt (by linarith)
      field_simp
      ring
    rwa [hval] at hcomb
  have hf'_mono : MonotoneOn f' (Set.Ioo 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    · exact fun x hx => (hf'_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hf'_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hf'_deriv x hx').deriv]
      have hx0 : 0 < x := hx'.1
      have hx1 : 0 < 1 - x := by linarith [hx'.2]
      have hsq : 0 ≤ (1 - 2 * x) ^ 2 / (x * (1 - x)) :=
        div_nonneg (sq_nonneg _) (mul_pos hx0 hx1).le
      have hid : x⁻¹ + (1 - x)⁻¹ - 4 = (1 - 2 * x) ^ 2 / (x * (1 - x)) := by
        field_simp [ne_of_gt hx0, ne_of_gt hx1]
        ring
      linarith
  have hfq : f q = 0 := by
    simp only [f, binaryKL, div_self (ne_of_gt hq0), div_self (ne_of_gt (by linarith : 0 < 1 - q)),
      Real.log_one, mul_zero, add_zero, sub_self]
    norm_num
  have hf'q : f' q = 0 := by
    simp only [f', div_self (ne_of_gt hq0), div_self (ne_of_gt (by linarith : 0 < 1 - q)),
      Real.log_one, sub_self, mul_zero]
  suffices h0 : 0 ≤ f p by
    simp only [f] at h0; linarith
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · -- Case p < q: on [p, q], f' ≤ f'(q) = 0, so f is antitone hence f(p) ≥ f(q) = 0
    have hsub : Set.Icc p q ⊆ Set.Ioo 0 1 := fun x hx =>
      ⟨lt_of_lt_of_le hp0 hx.1, lt_of_le_of_lt hx.2 hq1⟩
    have hanti : AntitoneOn f (Set.Icc p q) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc p q)
      · exact fun x hx => (hf_deriv x (hsub hx)).continuousAt.continuousWithinAt
      · exact fun x hx => (hf_deriv x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc p q := interior_subset hx
        rw [(hf_deriv x (hsub hx')).deriv]
        have := hf'_mono (hsub hx') ⟨hq0, hq1⟩ hx'.2
        linarith
    have := hanti (Set.left_mem_Icc.mpr (le_of_lt hpq)) (Set.right_mem_Icc.mpr (le_of_lt hpq)) (le_of_lt hpq)
    linarith
  · linarith
  · -- Case q < p: on [q, p], f' ≥ f'(q) = 0, so f is monotone hence f(p) ≥ f(q) = 0
    have hsub : Set.Icc q p ⊆ Set.Ioo 0 1 := fun x hx =>
      ⟨lt_of_lt_of_le hq0 hx.1, lt_of_le_of_lt hx.2 hp1⟩
    have hmono : MonotoneOn f (Set.Icc q p) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc q p)
      · exact fun x hx => (hf_deriv x (hsub hx)).continuousAt.continuousWithinAt
      · exact fun x hx => (hf_deriv x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc q p := interior_subset hx
        rw [(hf_deriv x (hsub hx')).deriv]
        have := hf'_mono ⟨hq0, hq1⟩ (hsub hx') hx'.1
        linarith
    have := hmono (Set.left_mem_Icc.mpr (le_of_lt hqp)) (Set.right_mem_Icc.mpr (le_of_lt hqp)) (le_of_lt hqp)
    linarith

/-- **Pointwise Transfer-Kernel Chain (`ab / L(a,b) ≤ L(a,b) ≤ (a + b) / 2`):**
For all `a, b ≥ 0`, the factorized density `Φ(a,b) = ab / L(a,b)` is bounded by `L(a,b)`,
which in turn is bounded by `(a + b) / 2`, with equality throughout when `a = b`. -/
theorem clpw_tail_pinning_scalar {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ transferDensity a b ∧
    transferDensity a b ≤ logMeanExt a b ∧
    logMeanExt a b ≤ (a + b) / 2 ∧
    (a = b → transferDensity a b = a ∧ logMeanExt a b = a) := by
  by_cases h0 : a ≤ 0 ∨ b ≤ 0
  · have ha0 : a = 0 ∨ b = 0 := h0.imp (fun h => le_antisymm h ha) (fun h => le_antisymm h hb)
    simp only [transferDensity, logMeanExt, h0, ↓reduceIte]
    refine ⟨le_rfl, le_rfl, by linarith, ?_⟩
    intro hab
    rcases ha0 with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · subst hab; exact ⟨rfl, rfl⟩
  · push Not at h0
    rcases h0 with ⟨ha_pos, hb_pos⟩
    have hnot : ¬ (a ≤ 0 ∨ b ≤ 0) := by push Not; exact ⟨ha_pos, hb_pos⟩
    by_cases hab : a = b
    · subst hab
      have hdiv : a * a / a = a := by field_simp [ne_of_gt ha_pos]
      have hL_eq : logMeanExt a a = a := by
        simp only [logMeanExt, hnot, ↓reduceIte]
      have hT_eq : transferDensity a a = a := by
        simp only [transferDensity, hnot, ↓reduceIte, hL_eq, hdiv]
      rw [hL_eq, hT_eq]
      exact ⟨le_of_lt ha_pos, le_rfl, by linarith, fun _ => ⟨rfl, rfl⟩⟩
    · have hL_eq : logMeanExt a b = (a - b) / (Real.log a - Real.log b) := by
        simp only [logMeanExt, hnot, hab, ↓reduceIte]
      have hT_eq : transferDensity a b = a * b / ((a - b) / (Real.log a - Real.log b)) := by
        simp only [transferDensity, hnot, ↓reduceIte, hL_eq]
      have hgm0 := CLPWInfoGeom.FiniteDichotomy.geomMean_lt_logMean ha_pos hb_pos hab
      have ham0 := CLPWInfoGeom.FiniteDichotomy.logMean_lt_arithMean ha_pos hb_pos hab
      simp only [CLPWInfoGeom.FiniteDichotomy.logMean, hab, ↓reduceIte] at hgm0 ham0
      have hL_pos : 0 < (a - b) / (Real.log a - Real.log b) :=
        lt_trans (Real.sqrt_pos.mpr (mul_pos ha_pos hb_pos)) hgm0
      have hsq : a * b < ((a - b) / (Real.log a - Real.log b)) ^ 2 := by
        have h1 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (a * b)]) hgm0
        rwa [Real.sq_sqrt (mul_nonneg ha hb)] at h1
      have hdiv_le : a * b / ((a - b) / (Real.log a - Real.log b)) ≤
          (a - b) / (Real.log a - Real.log b) := by
        rw [div_le_iff₀ hL_pos]
        nlinarith [hsq]
      rw [hL_eq, hT_eq]
      exact ⟨div_nonneg (mul_nonneg ha hb) (le_of_lt hL_pos), hdiv_le, le_of_lt ham0,
        fun h => absurd h hab⟩

/-- **Measure-Theoretic Near-Empty-de Sitter Kernel Pinning:**
For any nonnegative Borel probability density `P` on `[0, ∞)` (zero-extended on `(-∞, 0)`),
every `s > 0` obeys the exact chain
`K_P(s) ≤ K̃_P(s) ≤ (e^{-s} + ∫_s^∞ P(u) du) / 2`,
where equality holds throughout at the empty de Sitter Gibbs clock `P_eq(x) = e^{-x} 1_{x≥0}`. -/
theorem clpw_tail_pinning_measure
    {P : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hP_nn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ P x)
    (hP_int : IntegrableOn P (Ici 0) volume)
    (hP_norm : ∫ x in Ici (0 : ℝ), P x = 1)
    (hKP_meas : AEStronglyMeasurable
      (fun v => transferDensity (P v) (Real.exp s * P (v + s))) (volume.restrict (Ici 0)))
    (hKt_meas : AEStronglyMeasurable
      (fun v => logMeanExt (P v) (Real.exp s * P (v + s))) (volume.restrict (Ici 0))) :
    let K_P := Real.exp (-s) * ∫ v in Ici (0 : ℝ), transferDensity (P v) (Real.exp s * P (v + s))
    let Ktilde_P := Real.exp (-s) * ∫ v in Ici (0 : ℝ), logMeanExt (P v) (Real.exp s * P (v + s))
    K_P ≤ Ktilde_P ∧
    Ktilde_P ≤ (Real.exp (-s) + ∫ u in Ici s, P u) / 2 := by
  have hcomp_Ici : IntegrableOn P (Ici s) volume :=
    hP_int.mono_set (Ici_subset_Ici.mpr (le_of_lt hs))
  have hind_eq : (Ici (0 : ℝ)).indicator (fun x => P (x + s)) =
      (fun v : ℝ => (Ici s).indicator P (v + s)) := by
    funext v
    by_cases hv : 0 ≤ v
    · have hvs : s ≤ v + s := by linarith
      simp [Set.indicator_of_mem (Set.mem_Ici.mpr hv), Set.indicator_of_mem (Set.mem_Ici.mpr hvs)]
    · have hvs : ¬ (s ≤ v + s) := by linarith
      simp [Set.indicator_of_notMem (show v ∉ Ici (0 : ℝ) from hv),
            Set.indicator_of_notMem (show v + s ∉ Ici s from hvs)]
  have hshift_int : IntegrableOn (fun v => P (v + s)) (Ici 0) volume := by
    rw [← integrable_indicator_iff measurableSet_Ici, hind_eq]
    have hind_P : Integrable ((Ici s).indicator P) volume :=
      (integrable_indicator_iff measurableSet_Ici).mpr hcomp_Ici
    exact hind_P.comp_add_right s
  have hshift_eq : ∫ v in Ici (0 : ℝ), P (v + s) = ∫ u in Ici s, P u := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ici, hind_eq,
        MeasureTheory.integral_add_right_eq_self (fun u => (Ici s).indicator P u) s,
        MeasureTheory.integral_indicator measurableSet_Ici]
  have hmaj_int : IntegrableOn (fun v => (P v + Real.exp s * P (v + s)) / 2) (Ici 0) volume :=
    (hP_int.add (hshift_int.const_mul (Real.exp s))).div_const 2
  have hKt_int : IntegrableOn (fun v => logMeanExt (P v) (Real.exp s * P (v + s))) (Ici 0) volume := by
    apply Integrable.mono' hmaj_int hKt_meas
    filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    have hpv := hP_nn v hv
    have hpvs := hP_nn (v + s) (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hv]))
    have hsc := clpw_tail_pinning_scalar hpv (mul_nonneg (Real.exp_pos s).le hpvs)
    rw [Real.norm_of_nonneg (le_trans hsc.1 hsc.2.1)]
    exact hsc.2.2.1
  have hKP_int : IntegrableOn (fun v => transferDensity (P v) (Real.exp s * P (v + s))) (Ici 0) volume := by
    apply Integrable.mono' hKt_int hKP_meas
    filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    have hpv := hP_nn v hv
    have hpvs := hP_nn (v + s) (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hv]))
    have hsc := clpw_tail_pinning_scalar hpv (mul_nonneg (Real.exp_pos s).le hpvs)
    rw [Real.norm_of_nonneg hsc.1]
    exact hsc.2.1
  have h1 : ∫ v in Ici (0 : ℝ), transferDensity (P v) (Real.exp s * P (v + s)) ≤
      ∫ v in Ici (0 : ℝ), logMeanExt (P v) (Real.exp s * P (v + s)) := by
    apply MeasureTheory.integral_mono_ae hKP_int hKt_int
    filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    have hpv := hP_nn v hv
    have hpvs := hP_nn (v + s) (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hv]))
    exact (clpw_tail_pinning_scalar hpv (mul_nonneg (Real.exp_pos s).le hpvs)).2.1
  have h2 : ∫ v in Ici (0 : ℝ), logMeanExt (P v) (Real.exp s * P (v + s)) ≤
      ∫ v in Ici (0 : ℝ), (P v + Real.exp s * P (v + s)) / 2 := by
    apply MeasureTheory.integral_mono_ae hKt_int hmaj_int
    filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    have hpv := hP_nn v hv
    have hpvs := hP_nn (v + s) (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hv]))
    exact (clpw_tail_pinning_scalar hpv (mul_nonneg (Real.exp_pos s).le hpvs)).2.2.1
  have hmaj_eval : ∫ v in Ici (0 : ℝ), (P v + Real.exp s * P (v + s)) / 2 =
      (1 + Real.exp s * ∫ u in Ici s, P u) / 2 := by
    rw [MeasureTheory.integral_div,
        MeasureTheory.integral_add hP_int (hshift_int.const_mul (Real.exp s)),
        MeasureTheory.integral_const_mul, hP_norm, hshift_eq]
  rw [hmaj_eval] at h2
  have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos (-s)
  refine ⟨mul_le_mul_of_nonneg_left h1 hexp_pos.le, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left h2 hexp_pos.le
  have hsimp : Real.exp (-s) * ((1 + Real.exp s * ∫ u in Ici s, P u) / 2) =
      (Real.exp (-s) + ∫ u in Ici s, P u) / 2 := by
    have hcancel : Real.exp (-s) * Real.exp s = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (-s) * ((1 + Real.exp s * ∫ u in Ici s, P u) / 2)
        = (Real.exp (-s) + (Real.exp (-s) * Real.exp s) * ∫ u in Ici s, P u) / 2 := by ring
      _ = (Real.exp (-s) + ∫ u in Ici s, P u) / 2 := by rw [hcancel, one_mul]
  linarith

/-- **Near-Empty-de Sitter Pinsker Pinning Bound:**
Given `p_s ∈ (0, 1)` with binary KL `d_KL(p_s ‖ e^{-s}) ≤ ΔS` (`s > 0`, `ΔS ≥ 0`),
`(e^{-s} + p_s) / (2 e^{-s}) ≤ 1 + e^s * √(ΔS / 8)`. -/
theorem clpw_near_ds_pinsker_pinning {s p_s ΔS : ℝ}
    (hs : 0 < s) (hp0 : 0 < p_s) (hp1 : p_s < 1) (hΔS : 0 ≤ ΔS)
    (hkl : binaryKL p_s (Real.exp (-s)) ≤ ΔS) :
    (Real.exp (-s) + p_s) / (2 * Real.exp (-s)) ≤ 1 + Real.exp s * Real.sqrt (ΔS / 8) := by
  have hq0 : 0 < Real.exp (-s) := Real.exp_pos (-s)
  have hq1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpin := binary_kl_pinsker hp0 hp1 hq0 hq1
  have hsq : (p_s - Real.exp (-s)) ^ 2 ≤ ΔS / 2 := by linarith
  have hdiff : p_s - Real.exp (-s) ≤ Real.sqrt (ΔS / 2) := by
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs] at h1
    exact le_trans (le_abs_self _) h1
  have hhalf : (p_s - Real.exp (-s)) / 2 ≤ Real.sqrt (ΔS / 8) := by
    have hsqrt : Real.sqrt (ΔS / 2) / 2 = Real.sqrt (ΔS / 8) := by
      calc Real.sqrt (ΔS / 2) / 2
          = Real.sqrt (ΔS / 2) / Real.sqrt 4 := by norm_num
        _ = Real.sqrt ((ΔS / 2) / 4) := (Real.sqrt_div (by linarith : 0 ≤ ΔS / 2) 4).symm
        _ = Real.sqrt (ΔS / 8) := by congr 1; ring
    linarith
  have hrew : (Real.exp (-s) + p_s) / (2 * Real.exp (-s)) =
      1 + Real.exp s * ((p_s - Real.exp (-s)) / 2) := by
    have hcancel : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
    field_simp [ne_of_gt hq0]
    nlinarith [hcancel]
  rw [hrew]
  nlinarith [Real.exp_pos s]

/-! ### Part 5: Universal CLPW Entropy-Deficit Frontier (Fixed Budget, Target Precision & Measure-Integrated) -/

/-- **Universal Non-Asymptotic CLPW Entropy-Deficit Frontier (Fixed Budget `ΔS ≤ Δ`):**
For any clock with `φ(E_C) ≤ Δ` (`E_C > 0`, `Δ ≥ 0`), any constant `C > 0`, cutoff `Λ ≥ 0`,
and departure `dep` satisfying `C / (E_C + Λ / 2)² ≤ dep`,
`C / (E_*(Δ) + Λ / 2)² ≤ dep`. -/
theorem clpw_frontier_fixed_budget {Δ E_C C Λ dep : ℝ}
    (hΔ : 0 ≤ Δ) (hEC : 0 < E_C) (hC : 0 < C) (hΛ : 0 ≤ Λ)
    (hphi : phi E_C ≤ Δ)
    (hdep : C / (E_C + Λ / 2) ^ 2 ≤ dep) :
    C / (E_star Δ + Λ / 2) ^ 2 ≤ dep := by
  have hE_le : E_C ≤ E_star Δ := (elem_lambert_energy_ceiling hΔ).2.2.2 E_C hEC hphi
  have hden1 : 0 < E_C + Λ / 2 := by linarith
  have hden2 : E_C + Λ / 2 ≤ E_star Δ + Λ / 2 := by linarith
  have hsq : (E_C + Λ / 2) ^ 2 ≤ (E_star Δ + Λ / 2) ^ 2 := by nlinarith
  have hdiv : C / (E_star Δ + Λ / 2) ^ 2 ≤ C / (E_C + Λ / 2) ^ 2 :=
    div_le_div_of_nonneg_left (le_of_lt hC) (sq_pos_of_pos hden1) hsq
  exact le_trans hdiv hdep

/-- **Universal CLPW Entropy-Deficit Lower Bound with Exact Logarithmic Shift (`- (1/2) ln(1/ε)`):**
Whenever a clock with mean energy `E_C > 0` and CLPW entropy deficit `ΔS ≥ φ(E_C)` achieves
fractional departure `dep ≤ ε` (`0 < ε`) while obeying `C / (E_C + Λ / 2)² ≤ dep`
(`C > 0, Λ ≥ 0`, in the regime `1 ≤ √(C / ε) - Λ / 2`), we have:
1. `φ(√(C / ε) - Λ / 2) ≤ ΔS`, and
2. Explicitly isolating the leading `ε^{-1/2}` and universal subleading `- (1/2) ln(1/ε)` terms:
   `√(C / ε) - (1 / 2) * ln(1 / ε) - (1 + Λ / 2 + ln(√C)) ≤ ΔS`. -/
theorem clpw_frontier_target_precision_log_shift {ΔS E_C C Λ dep ε : ℝ}
    (hEC : 0 < E_C) (hC : 0 < C) (hΛ : 0 ≤ Λ) (hε : 0 < ε)
    (hphi : phi E_C ≤ ΔS)
    (hdep : C / (E_C + Λ / 2) ^ 2 ≤ dep)
    (htarget : dep ≤ ε)
    (hreg : 1 ≤ Real.sqrt (C / ε) - Λ / 2) :
    phi (Real.sqrt (C / ε) - Λ / 2) ≤ ΔS ∧
    Real.sqrt (C / ε) - (1 / 2) * Real.log (1 / ε) - (1 + Λ / 2 + Real.log (Real.sqrt C)) ≤ ΔS := by
  have hden_pos : 0 < E_C + Λ / 2 := by linarith
  have hle_eps : C / (E_C + Λ / 2) ^ 2 ≤ ε := le_trans hdep htarget
  have hsq : C / ε ≤ (E_C + Λ / 2) ^ 2 := by
    rw [div_le_iff₀ hε]
    have h1 := (div_le_iff₀ (sq_pos_of_pos hden_pos)).mp hle_eps
    linarith
  have hrt : Real.sqrt (C / ε) ≤ E_C + Λ / 2 := by
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (le_of_lt hden_pos)] at h1
  set E0 : ℝ := Real.sqrt (C / ε) - Λ / 2
  have hE0_le : E0 ≤ E_C := by simp only [E0]; linarith
  have hE0_ge1 : 1 ≤ E0 := hreg
  have hE_ge1 : 1 ≤ E_C := le_trans hE0_ge1 hE0_le
  have hphi_le : phi E0 ≤ phi E_C := by
    rcases eq_or_lt_of_le hE0_le with heq | hlt
    · rw [heq]
    · exact le_of_lt (phi_nonneg_and_strictMonoOn.2 (Set.mem_Ici.mpr hE0_ge1)
        (Set.mem_Ici.mpr hE_ge1) hlt)
  have h1 : phi E0 ≤ ΔS := le_trans hphi_le hphi
  refine ⟨h1, ?_⟩
  have hE0_pos : 0 < E0 := lt_of_lt_of_le zero_lt_one hE0_ge1
  have hrt_pos : 0 < Real.sqrt (C / ε) := Real.sqrt_pos.mpr (div_pos hC hε)
  have hE0_le_rt : E0 ≤ Real.sqrt (C / ε) := by simp only [E0]; linarith
  have hlog_le : Real.log E0 ≤ Real.log (Real.sqrt (C / ε)) :=
    Real.log_le_log hE0_pos hE0_le_rt
  have hlog_rt : Real.log (Real.sqrt (C / ε)) =
      Real.log (Real.sqrt C) + (1 / 2) * Real.log (1 / ε) := by
    rw [Real.sqrt_div (le_of_lt hC),
        Real.log_div (ne_of_gt (Real.sqrt_pos.mpr hC)) (ne_of_gt (Real.sqrt_pos.mpr hε)),
        Real.log_sqrt (le_of_lt hε),
        Real.log_div one_ne_zero (ne_of_gt hε), Real.log_one]
    ring
  unfold phi at h1
  simp only [E0] at h1
  linarith

/-- **Measure-Theoretic Integrated CLPW Frontier (Factorized and Optimal-Recovery):**
For EVERY KMS-finite Borel spectral measure `μ` on `ℝ` with `μ (Icc (-Λ) Λ \ {0}) ≠ 0`,
any clock with `φ(E_C) ≤ Δ` (`E_C > 0, Δ ≥ 0`), and any measurable factorized kernel `K_P`
(obeying `cOmega / (E_C + |s|/2)² ≤ 1 - K_P/K_BKM`) or optimal-recovery kernel `K_opt`
(obeying `bOmega / (E_C + |s|/2)² ≤ 1 - K_BKM/K_opt`), the integrated departures obey:
- Factorized: `C_Λ / (E_*(Δ) + Λ / 2)² ≤ 1 - H_P / g_BKM`,
- Entangled optimal recovery: `B_Λ^opt / (E_*(Δ) + Λ / 2)² ≤ 1 - g_BKM / H_opt`,
with strictly positive constants `C_Λ, B_Λ^opt > 0`. -/
theorem clpw_measure_frontier_integrated
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hkms : Integrable (fun s => Real.exp (-s)) μ)
    {Λ : ℝ} (hΛ : 0 < Λ) (hsupp : μ (Icc (-Λ) Λ \ {0}) ≠ 0)
    {E_C Δ : ℝ} (hEC : 0 < E_C) (hΔ : 0 ≤ Δ) (hphi : phi E_C ≤ Δ)
    {K_P K_opt : ℝ → ℝ}
    (hKP_meas : Measurable K_P)
    (hKP_nn : ∀ s, 0 ≤ K_P s)
    (hKP_le : ∀ s, K_P s ≤ CLPWInfoGeom.SpectralTransfer.K_BKM s)
    (hdef_P : ∀ s, s ≠ 0 →
      CLPWInfoGeom.SpectralTransfer.K_BKM s *
        (CLPWInfoGeom.SpectralTransfer.cOmega s / (E_C + |s| / 2) ^ 2) ≤
      CLPWInfoGeom.SpectralTransfer.K_BKM s - K_P s)
    (hKopt_meas : Measurable K_opt)
    (hKopt_int : Integrable K_opt μ)
    (hKopt_pos : ∀ s, 0 < K_opt s)
    (hKopt_ge : ∀ s, CLPWInfoGeom.CorrelatedBridge.K_BKM s ≤ K_opt s)
    (hdef_opt : ∀ s, s ≠ 0 →
      CLPWInfoGeom.CorrelatedBridge.bOmega s / (E_C + |s| / 2) ^ 2 ≤
      1 - CLPWInfoGeom.CorrelatedBridge.K_BKM s / K_opt s) :
    let gBKM := ∫ s, CLPWInfoGeom.SpectralTransfer.K_BKM s ∂μ
    let C_Λ := (∫ s in Icc (-Λ) Λ,
      CLPWInfoGeom.SpectralTransfer.K_BKM s * CLPWInfoGeom.SpectralTransfer.cOmega s ∂μ) / gBKM
    let B_Λ := (∫ s in Icc (-Λ) Λ,
      CLPWInfoGeom.CorrelatedBridge.K_BKM s * CLPWInfoGeom.CorrelatedBridge.bOmega s ∂μ) /
      (∫ s, CLPWInfoGeom.CorrelatedBridge.K_BKM s ∂μ)
    0 < C_Λ ∧
    C_Λ / (E_star Δ + Λ / 2) ^ 2 ≤ 1 - (∫ s, K_P s ∂μ) / gBKM ∧
    0 < B_Λ ∧
    B_Λ / (E_star Δ + Λ / 2) ^ 2 ≤
      1 - (∫ s, CLPWInfoGeom.CorrelatedBridge.K_BKM s ∂μ) / (∫ s, K_opt s ∂μ) := by
  have hC_pos := CLPWInfoGeom.SpectralTransfer.cutoff_constant_pos hkms hΛ hsupp
  have hdef_P_all : ∀ s,
      CLPWInfoGeom.SpectralTransfer.K_BKM s *
        (CLPWInfoGeom.SpectralTransfer.cOmega s / (E_C + |s| / 2) ^ 2) ≤
      CLPWInfoGeom.SpectralTransfer.K_BKM s - K_P s := by
    intro s
    by_cases hs : s = 0
    · subst hs
      simp only [CLPWInfoGeom.SpectralTransfer.cOmega, ↓reduceIte, zero_div, mul_zero]
      linarith [hKP_le 0]
    · exact hdef_P s hs
  have hfac_bound := CLPWInfoGeom.SpectralTransfer.spectral_measure_cutoff_deficit_bound
    hkms (le_of_lt hEC) hΛ hKP_meas hKP_nn hKP_le hdef_P_all
  -- Factorized part
  have hK_int := (CLPWInfoGeom.SpectralTransfer.integrable_kernels_of_kms_finite hkms).2.2.1
  have hKP_int : Integrable K_P μ := by
    apply hK_int.mono' hKP_meas.aestronglyMeasurable
    filter_upwards with s
    rw [Real.norm_of_nonneg (hKP_nn s)]
    exact hKP_le s
  have hgBKM_pos : 0 < ∫ s, CLPWInfoGeom.SpectralTransfer.K_BKM s ∂μ := by
    have hK_pos : ∀ s, 0 < CLPWInfoGeom.SpectralTransfer.K_BKM s := fun s => by
      by_cases hs : s = 0
      · simp [CLPWInfoGeom.SpectralTransfer.K_BKM, hs]
      · exact (CLPWInfoGeom.SpectralTransfer.K_pointwise_strict hs).1.trans
          ((CLPWInfoGeom.SpectralTransfer.K_pointwise_strict hs).2.1.trans
            (CLPWInfoGeom.SpectralTransfer.K_pointwise_strict hs).2.2.1)
    have hne : μ Set.univ ≠ 0 := by
      intro h0
      apply hsupp
      exact measure_mono_null (Set.subset_univ _) h0
    exact (MeasureTheory.integral_pos_iff_support_of_nonneg (fun s => le_of_lt (hK_pos s)) hK_int).mpr (by
      have hsup : Function.support CLPWInfoGeom.SpectralTransfer.K_BKM = Set.univ := by
        ext s; simp [ne_of_gt (hK_pos s)]
      rw [hsup]; exact pos_iff_ne_zero.mpr hne)
  have hC_div_pos : 0 < (∫ s in Icc (-Λ) Λ,
      CLPWInfoGeom.SpectralTransfer.K_BKM s * CLPWInfoGeom.SpectralTransfer.cOmega s ∂μ) /
      (∫ s, CLPWInfoGeom.SpectralTransfer.K_BKM s ∂μ) := div_pos hC_pos hgBKM_pos
  have hfac_norm : ((∫ s in Icc (-Λ) Λ,
      CLPWInfoGeom.SpectralTransfer.K_BKM s * CLPWInfoGeom.SpectralTransfer.cOmega s ∂μ) /
      (∫ s, CLPWInfoGeom.SpectralTransfer.K_BKM s ∂μ)) / (E_C + Λ / 2) ^ 2 ≤
      1 - (∫ s, K_P s ∂μ) / (∫ s, CLPWInfoGeom.SpectralTransfer.K_BKM s ∂μ) := by
    have hsub_eq : ∫ s, (CLPWInfoGeom.SpectralTransfer.K_BKM s - K_P s) ∂μ =
        (∫ s, CLPWInfoGeom.SpectralTransfer.K_BKM s ∂μ) - (∫ s, K_P s ∂μ) :=
      MeasureTheory.integral_sub hK_int hKP_int
    rw [hsub_eq] at hfac_bound
    have h1 := div_le_div_of_nonneg_right hfac_bound (le_of_lt hgBKM_pos)
    have hrew_l : ((∫ s in Icc (-Λ) Λ,
        CLPWInfoGeom.SpectralTransfer.K_BKM s * CLPWInfoGeom.SpectralTransfer.cOmega s ∂μ) /
        (E_C + Λ / 2) ^ 2) / (∫ s, CLPWInfoGeom.SpectralTransfer.K_BKM s ∂μ) =
        ((∫ s in Icc (-Λ) Λ,
        CLPWInfoGeom.SpectralTransfer.K_BKM s * CLPWInfoGeom.SpectralTransfer.cOmega s ∂μ) /
        (∫ s, CLPWInfoGeom.SpectralTransfer.K_BKM s ∂μ)) / (E_C + Λ / 2) ^ 2 := by ring
    have hrew_r : ((∫ s, CLPWInfoGeom.SpectralTransfer.K_BKM s ∂μ) - (∫ s, K_P s ∂μ)) /
        (∫ s, CLPWInfoGeom.SpectralTransfer.K_BKM s ∂μ) =
        1 - (∫ s, K_P s ∂μ) / (∫ s, CLPWInfoGeom.SpectralTransfer.K_BKM s ∂μ) := by
      field_simp [ne_of_gt hgBKM_pos]
    linarith
  have hfac_clpw := clpw_frontier_fixed_budget hΔ hEC hC_div_pos (le_of_lt hΛ) hphi hfac_norm
  -- Optimal-recovery part (reusing CorrelatedBridge.measure_ratio_deficit_ge_harmonic)
  have hgBKM2_eq : (∫ s, CLPWInfoGeom.CorrelatedBridge.K_BKM s ∂μ) =
      (∫ s, CLPWInfoGeom.SpectralTransfer.K_BKM s ∂μ) := by
    congr 1
  have hgBKM2_pos : 0 < ∫ s, CLPWInfoGeom.CorrelatedBridge.K_BKM s ∂μ := by
    rwa [hgBKM2_eq]
  have hopt_harm := CLPWInfoGeom.CorrelatedBridge.measure_ratio_deficit_ge_harmonic
    hkms hKopt_meas hKopt_ge hKopt_int hgBKM2_pos
  -- Prove B_Λ > 0 and B_Λ / (E_C + Λ/2)² ≤ 1 - gBKM / H_opt
  have hK2_int : Integrable CLPWInfoGeom.CorrelatedBridge.K_BKM μ := by
    have h := (CLPWInfoGeom.SpectralTransfer.integrable_kernels_of_kms_finite hkms).2.2.1
    exact h
  have htanh_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.tanh u := fun u hu => by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    have h1 : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
    exact div_nonneg (by linarith) (Real.cosh_pos u).le
  have htanh_pos : ∀ u : ℝ, 0 < u → 0 < Real.tanh u := fun u hu => by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    have h1 : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
    exact div_pos (by linarith) (Real.cosh_pos u)
  have hb_nonneg : ∀ s, 0 ≤ CLPWInfoGeom.CorrelatedBridge.bOmega s := fun s => by
    unfold CLPWInfoGeom.CorrelatedBridge.bOmega
    have h1 : 0 ≤ Real.tanh (|s| / 4) := htanh_nn _ (by positivity)
    positivity
  have hb_pos : ∀ s, s ≠ 0 → 0 < CLPWInfoGeom.CorrelatedBridge.bOmega s := fun s hs => by
    unfold CLPWInfoGeom.CorrelatedBridge.bOmega
    have h1 : 0 < Real.tanh (|s| / 4) := htanh_pos _ (by positivity)
    have h2 : 0 < |s| := abs_pos.mpr hs
    positivity
  have hb_le : ∀ s ∈ Icc (-Λ) Λ, CLPWInfoGeom.CorrelatedBridge.bOmega s ≤ Λ / 4 := fun s hs => by
    unfold CLPWInfoGeom.CorrelatedBridge.bOmega
    have habs : |s| ≤ Λ := abs_le.mpr hs
    have htanh_le : Real.tanh (|s| / 4) ≤ 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos _)]
      have h := Real.sinh_lt_cosh (|s| / 4)
      linarith
    have h1 : |s| * Real.tanh (|s| / 4) ≤ Λ * 1 :=
      mul_le_mul habs htanh_le (htanh_nn _ (by positivity)) (le_of_lt hΛ)
    linarith
  have hK2_pos : ∀ s, 0 < CLPWInfoGeom.CorrelatedBridge.K_BKM s := fun s => by
    by_cases hs : s = 0
    · simp [CLPWInfoGeom.CorrelatedBridge.K_BKM, hs]
    · exact (CLPWInfoGeom.SpectralTransfer.K_pointwise_strict hs).1.trans
        ((CLPWInfoGeom.SpectralTransfer.K_pointwise_strict hs).2.1.trans
          (CLPWInfoGeom.SpectralTransfer.K_pointwise_strict hs).2.2.1)
  have hKb_int : IntegrableOn
      (fun s => CLPWInfoGeom.CorrelatedBridge.K_BKM s * CLPWInfoGeom.CorrelatedBridge.bOmega s)
      (Icc (-Λ) Λ) μ := by
    have hmeas : AEStronglyMeasurable
        (fun s => CLPWInfoGeom.CorrelatedBridge.K_BKM s * CLPWInfoGeom.CorrelatedBridge.bOmega s)
        (μ.restrict (Icc (-Λ) Λ)) :=
      hK2_int.aestronglyMeasurable.restrict.mul
        CLPWInfoGeom.CorrelatedBridge.bOmega_measurable.aestronglyMeasurable
    apply Integrable.mono' (hK2_int.integrableOn.const_mul (Λ / 4)) hmeas
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (hK2_pos s)) (hb_nonneg s))]
    have h1 := mul_le_mul_of_nonneg_left (hb_le s hs) (le_of_lt (hK2_pos s))
    linarith
  have hBnum_pos : 0 < ∫ s in Icc (-Λ) Λ,
      CLPWInfoGeom.CorrelatedBridge.K_BKM s * CLPWInfoGeom.CorrelatedBridge.bOmega s ∂μ := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg
      (fun s => mul_nonneg (le_of_lt (hK2_pos s)) (hb_nonneg s)) hKb_int]
    have hsub : Icc (-Λ) Λ \ {0} ⊆
        Function.support (fun s => CLPWInfoGeom.CorrelatedBridge.K_BKM s *
          CLPWInfoGeom.CorrelatedBridge.bOmega s) := by
      intro s hs
      simp only [Function.mem_support, ne_eq]
      exact ne_of_gt (mul_pos (hK2_pos s) (hb_pos s (Set.mem_sdiff_singleton.mp hs).2))
    have hmeas_pos : 0 < (μ.restrict (Icc (-Λ) Λ)) (Icc (-Λ) Λ \ {0}) := by
      rw [Measure.restrict_apply (measurableSet_Icc.diff (measurableSet_singleton 0)),
          Set.inter_eq_left.mpr Set.sdiff_subset]
      exact pos_iff_ne_zero.mpr hsupp
    exact lt_of_lt_of_le hmeas_pos (measure_mono hsub)
  have hB_pos : 0 < (∫ s in Icc (-Λ) Λ,
      CLPWInfoGeom.CorrelatedBridge.K_BKM s * CLPWInfoGeom.CorrelatedBridge.bOmega s ∂μ) /
      (∫ s, CLPWInfoGeom.CorrelatedBridge.K_BKM s ∂μ) := div_pos hBnum_pos hgBKM2_pos
  -- Bound ∫_{Icc (-Λ) Λ} K_BKM * bOmega / (E_C + Λ/2)² ≤ ∫ K_BKM * (1 - K_BKM / K_opt)
  have hdef_int : Integrable
      (fun s => CLPWInfoGeom.CorrelatedBridge.K_BKM s *
        (1 - CLPWInfoGeom.CorrelatedBridge.K_BKM s / K_opt s)) μ := by
    have hmeas : Measurable
        (fun s => CLPWInfoGeom.CorrelatedBridge.K_BKM s *
          (1 - CLPWInfoGeom.CorrelatedBridge.K_BKM s / K_opt s)) :=
      CLPWInfoGeom.CorrelatedBridge.K_BKM_measurable.mul
        (measurable_const.sub (CLPWInfoGeom.CorrelatedBridge.K_BKM_measurable.div hKopt_meas))
    apply Integrable.mono' hK2_int hmeas.aestronglyMeasurable
    filter_upwards with s
    have hratio_le : CLPWInfoGeom.CorrelatedBridge.K_BKM s / K_opt s ≤ 1 :=
      (div_le_one (hKopt_pos s)).mpr (hKopt_ge s)
    have hratio_nn : 0 ≤ CLPWInfoGeom.CorrelatedBridge.K_BKM s / K_opt s :=
      div_nonneg (le_of_lt (hK2_pos s)) (le_of_lt (hKopt_pos s))
    rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (hK2_pos s)) (by linarith))]
    nlinarith [hK2_pos s]
  have hcut_le : (∫ s in Icc (-Λ) Λ,
      CLPWInfoGeom.CorrelatedBridge.K_BKM s * CLPWInfoGeom.CorrelatedBridge.bOmega s ∂μ) /
      (E_C + Λ / 2) ^ 2 ≤
      ∫ s, CLPWInfoGeom.CorrelatedBridge.K_BKM s *
        (1 - CLPWInfoGeom.CorrelatedBridge.K_BKM s / K_opt s) ∂μ := by
    have h1 : (∫ s in Icc (-Λ) Λ,
        CLPWInfoGeom.CorrelatedBridge.K_BKM s * CLPWInfoGeom.CorrelatedBridge.bOmega s ∂μ) /
        (E_C + Λ / 2) ^ 2 =
        ∫ s in Icc (-Λ) Λ,
          CLPWInfoGeom.CorrelatedBridge.K_BKM s *
            (CLPWInfoGeom.CorrelatedBridge.bOmega s / (E_C + Λ / 2) ^ 2) ∂μ := by
      rw [← MeasureTheory.integral_div]
      congr 1; funext s; ring
    rw [h1]
    have h2 : ∫ s in Icc (-Λ) Λ,
        CLPWInfoGeom.CorrelatedBridge.K_BKM s *
          (CLPWInfoGeom.CorrelatedBridge.bOmega s / (E_C + Λ / 2) ^ 2) ∂μ ≤
        ∫ s in Icc (-Λ) Λ,
          CLPWInfoGeom.CorrelatedBridge.K_BKM s *
            (1 - CLPWInfoGeom.CorrelatedBridge.K_BKM s / K_opt s) ∂μ := by
      apply MeasureTheory.integral_mono_ae (by
        have h := hKb_int.div_const ((E_C + Λ / 2) ^ 2)
        have heq : (fun s => CLPWInfoGeom.CorrelatedBridge.K_BKM s *
            (CLPWInfoGeom.CorrelatedBridge.bOmega s / (E_C + Λ / 2) ^ 2)) =
            (fun s => CLPWInfoGeom.CorrelatedBridge.K_BKM s *
              CLPWInfoGeom.CorrelatedBridge.bOmega s / (E_C + Λ / 2) ^ 2) := by
          funext s; ring
        rwa [heq]) hdef_int.integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      by_cases hs0 : s = 0
      · subst hs0
        simp only [CLPWInfoGeom.CorrelatedBridge.bOmega, abs_zero, zero_mul, zero_div, mul_zero]
        have hratio_le : CLPWInfoGeom.CorrelatedBridge.K_BKM 0 / K_opt 0 ≤ 1 :=
          (div_le_one (hKopt_pos 0)).mpr (hKopt_ge 0)
        exact mul_nonneg (le_of_lt (hK2_pos 0)) (by linarith)
      · have habs : |s| ≤ Λ := abs_le.mpr hs
        have hden_le : E_C + |s| / 2 ≤ E_C + Λ / 2 := by linarith
        have hden_pos : 0 < E_C + |s| / 2 := by positivity
        have hsq_le : (E_C + |s| / 2) ^ 2 ≤ (E_C + Λ / 2) ^ 2 := by nlinarith
        have hb_div : CLPWInfoGeom.CorrelatedBridge.bOmega s / (E_C + Λ / 2) ^ 2 ≤
            CLPWInfoGeom.CorrelatedBridge.bOmega s / (E_C + |s| / 2) ^ 2 :=
          div_le_div_of_nonneg_left (hb_nonneg s) (sq_pos_of_pos hden_pos) hsq_le
        exact mul_le_mul_of_nonneg_left (le_trans hb_div (hdef_opt s hs0)) (le_of_lt (hK2_pos s))
    have h3 : ∫ s in Icc (-Λ) Λ,
        CLPWInfoGeom.CorrelatedBridge.K_BKM s *
          (1 - CLPWInfoGeom.CorrelatedBridge.K_BKM s / K_opt s) ∂μ ≤
        ∫ s, CLPWInfoGeom.CorrelatedBridge.K_BKM s *
          (1 - CLPWInfoGeom.CorrelatedBridge.K_BKM s / K_opt s) ∂μ := by
      apply MeasureTheory.setIntegral_le_integral hdef_int
      filter_upwards with s
      have hratio_le : CLPWInfoGeom.CorrelatedBridge.K_BKM s / K_opt s ≤ 1 :=
        (div_le_one (hKopt_pos s)).mpr (hKopt_ge s)
      exact mul_nonneg (le_of_lt (hK2_pos s)) (by linarith)
    exact le_trans h2 h3
  have hopt_norm : ((∫ s in Icc (-Λ) Λ,
      CLPWInfoGeom.CorrelatedBridge.K_BKM s * CLPWInfoGeom.CorrelatedBridge.bOmega s ∂μ) /
      (∫ s, CLPWInfoGeom.CorrelatedBridge.K_BKM s ∂μ)) / (E_C + Λ / 2) ^ 2 ≤
      1 - (∫ s, CLPWInfoGeom.CorrelatedBridge.K_BKM s ∂μ) / (∫ s, K_opt s ∂μ) := by
    have h1 := div_le_div_of_nonneg_right hcut_le (le_of_lt hgBKM2_pos)
    have hrew : ((∫ s in Icc (-Λ) Λ,
        CLPWInfoGeom.CorrelatedBridge.K_BKM s * CLPWInfoGeom.CorrelatedBridge.bOmega s ∂μ) /
        (E_C + Λ / 2) ^ 2) / (∫ s, CLPWInfoGeom.CorrelatedBridge.K_BKM s ∂μ) =
        ((∫ s in Icc (-Λ) Λ,
        CLPWInfoGeom.CorrelatedBridge.K_BKM s * CLPWInfoGeom.CorrelatedBridge.bOmega s ∂μ) /
        (∫ s, CLPWInfoGeom.CorrelatedBridge.K_BKM s ∂μ)) / (E_C + Λ / 2) ^ 2 := by ring
    linarith [hopt_harm]
  have hopt_clpw := clpw_frontier_fixed_budget hΔ hEC hB_pos (le_of_lt hΛ) hphi hopt_norm
  exact ⟨hC_div_pos, hfac_clpw, hB_pos, hopt_clpw⟩

/-- **Constructive Matching Upper Envelope (`A / √ε - (1/2) ln(1/ε) + c_fam`):**
Any scale family with mean energy `E_C = κ T`, entropy deficit `ΔS(T) = E_C - ln E_C + c_fam`,
and departure bound `dep(T) ≤ D_0 / T²` (such as Gamma-3 with `κ = 3, c_fam = ln(3/2) - 2γ`,
or compact `sin²` with `κ = 1/2, c_fam = 1 - 2 ln 2`) attains `dep(T) ≤ ε` at
`T = √(D_0 / ε)` with exact entropy deficit
`ΔS(T) = (κ √D_0) / √ε - (1 / 2) ln(1 / ε) + (c_fam - ln(κ √D_0))`. -/
theorem clpw_constructive_log_shift_upper {κ D0 c_fam ε : ℝ}
    (hκ : 0 < κ) (hD0 : 0 < D0) (hε : 0 < ε) :
    let T := Real.sqrt (D0 / ε)
    let E_C := κ * T
    D0 / T ^ 2 = ε ∧
    E_C - Real.log E_C + c_fam =
      (κ * Real.sqrt D0) / Real.sqrt ε - (1 / 2) * Real.log (1 / ε) +
        (c_fam - Real.log (κ * Real.sqrt D0)) := by
  dsimp only
  have hT_pos : 0 < Real.sqrt (D0 / ε) := Real.sqrt_pos.mpr (div_pos hD0 hε)
  have hT_sq : Real.sqrt (D0 / ε) ^ 2 = D0 / ε := Real.sq_sqrt (div_nonneg (le_of_lt hD0) (le_of_lt hε))
  constructor
  · rw [hT_sq]
    field_simp [ne_of_gt hD0, ne_of_gt hε]
  · have hE_eq : κ * Real.sqrt (D0 / ε) = (κ * Real.sqrt D0) / Real.sqrt ε := by
      rw [Real.sqrt_div (le_of_lt hD0)]
      ring
    have hlogE : Real.log (κ * Real.sqrt (D0 / ε)) =
        Real.log (κ * Real.sqrt D0) + (1 / 2) * Real.log (1 / ε) := by
      rw [hE_eq,
          Real.log_div (ne_of_gt (mul_pos hκ (Real.sqrt_pos.mpr hD0)))
            (ne_of_gt (Real.sqrt_pos.mpr hε)),
          Real.log_sqrt (le_of_lt hε),
          Real.log_div one_ne_zero (ne_of_gt hε), Real.log_one]
      ring
    rw [hlogE, hE_eq]
    ring

/-! ### Part 4: Scalar Convexity, Convolution-Contraction, and Mixture Tail Bounds for Sharp Asymptotics -/

/-- **Joint Convexity of Fisher-Information Density `(q, p) ↦ q² / p`:**
For any `p₁, p₂ > 0`, `q₁, q₂ ∈ ℝ`, and `θ ∈ [0, 1]`,
`(θ q₁ + (1 - θ) q₂)² / (θ p₁ + (1 - θ) p₂) ≤ θ (q₁² / p₁) + (1 - θ) (q₂² / p₂)`.
Powers both `J(p_η) ≤ (1 - η) J_* + η J(p_Γ)` and convolution contraction `J(μ * r_δ) ≤ J(r_δ)`. -/
theorem fisher_density_jointly_convex {p₁ p₂ q₁ q₂ θ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (θ * q₁ + (1 - θ) * q₂) ^ 2 / (θ * p₁ + (1 - θ) * p₂) ≤
      θ * (q₁ ^ 2 / p₁) + (1 - θ) * (q₂ ^ 2 / p₂) := by
  have h1m : 0 ≤ 1 - θ := by linarith
  have hden : 0 < θ * p₁ + (1 - θ) * p₂ := by
    rcases eq_or_lt_of_le hθ0 with rfl | hpos
    · simpa using hp₂
    · exact add_pos_of_pos_of_nonneg (mul_pos hpos hp₁) (mul_nonneg h1m (le_of_lt hp₂))
  rw [div_le_iff₀ hden]
  have hdiff :
      (θ * (q₁ ^ 2 / p₁) + (1 - θ) * (q₂ ^ 2 / p₂)) * (θ * p₁ + (1 - θ) * p₂) -
        (θ * q₁ + (1 - θ) * q₂) ^ 2 =
      θ * (1 - θ) * (q₁ * p₂ - q₂ * p₁) ^ 2 / (p₁ * p₂) := by
    field_simp [ne_of_gt hp₁, ne_of_gt hp₂]
    ring
  have hnn : 0 ≤ θ * (1 - θ) * (q₁ * p₂ - q₂ * p₁) ^ 2 / (p₁ * p₂) := by positivity
  linarith

/-- **Joint Convexity of the Harmonic-Divergence Integrand `Φ_α(a, b) = (a - b)² / (α a + (1 - α) b)`:**
For any `α ∈ (0, 1)`, `a₁, a₂, b₁, b₂ > 0`, and `θ ∈ [0, 1]`,
`Φ_α(θ a₁ + (1 - θ) a₂, θ b₁ + (1 - θ) b₂) ≤ θ Φ_α(a₁, b₁) + (1 - θ) Φ_α(a₂, b₂)`.
Under Tonelli's theorem, this proves convolution contraction `I_α(p * r_δ; h) ≤ I_α(p; h)` and
hence `ε_{p * r_δ}(s) ≤ ε_p(s)`. -/
theorem harmonic_divergence_jointly_convex {α a₁ a₂ b₁ b₂ θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let a := θ * a₁ + (1 - θ) * a₂
    let b := θ * b₁ + (1 - θ) * b₂
    (a - b) ^ 2 / (α * a + (1 - α) * b) ≤
      θ * ((a₁ - b₁) ^ 2 / (α * a₁ + (1 - α) * b₁)) +
        (1 - θ) * ((a₂ - b₂) ^ 2 / (α * a₂ + (1 - α) * b₂)) := by
  dsimp only
  have h1mα : 0 < 1 - α := by linarith
  have hp₁ : 0 < α * a₁ + (1 - α) * b₁ := by positivity
  have hp₂ : 0 < α * a₂ + (1 - α) * b₂ := by positivity
  have hfc := fisher_density_jointly_convex hp₁ hp₂ hθ0 hθ1 (q₁ := a₁ - b₁) (q₂ := a₂ - b₂)
  have hnum : θ * (a₁ - b₁) + (1 - θ) * (a₂ - b₂) =
      (θ * a₁ + (1 - θ) * a₂) - (θ * b₁ + (1 - θ) * b₂) := by ring
  have hden : θ * (α * a₁ + (1 - α) * b₁) + (1 - θ) * (α * a₂ + (1 - α) * b₂) =
      α * (θ * a₁ + (1 - θ) * a₂) + (1 - α) * (θ * b₁ + (1 - θ) * b₂) := by ring
  rwa [hnum, hden] at hfc

/-- **Joint Convexity of Squared Hellinger Integrand `(a, b) ↦ (√a - √b)²`:**
For all `a₁, a₂, b₁, b₂ ≥ 0` and `θ ∈ [0, 1]`,
`(√(θ a₁ + (1 - θ) a₂) - √(θ b₁ + (1 - θ) b₂))² ≤ θ (√a₁ - √b₁)² + (1 - θ) (√a₂ - √b₂)²`.
Used with Jensen and difference quotients to certify `√(μ * r_δ) ∈ H¹₀(0, ∞)` unconditionally. -/
theorem hellinger_sq_jointly_convex {a₁ a₂ b₁ b₂ θ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (Real.sqrt (θ * a₁ + (1 - θ) * a₂) - Real.sqrt (θ * b₁ + (1 - θ) * b₂)) ^ 2 ≤
      θ * (Real.sqrt a₁ - Real.sqrt b₁) ^ 2 + (1 - θ) * (Real.sqrt a₂ - Real.sqrt b₂) ^ 2 := by
  have h1m : 0 ≤ 1 - θ := by linarith
  have ha_nn : 0 ≤ θ * a₁ + (1 - θ) * a₂ := by positivity
  have hb_nn : 0 ≤ θ * b₁ + (1 - θ) * b₂ := by positivity
  have hcs_sq : (θ * Real.sqrt (a₁ * b₁) + (1 - θ) * Real.sqrt (a₂ * b₂)) ^ 2 ≤
      (θ * a₁ + (1 - θ) * a₂) * (θ * b₁ + (1 - θ) * b₂) := by
    have hdiff :
        (θ * a₁ + (1 - θ) * a₂) * (θ * b₁ + (1 - θ) * b₂) -
          (θ * Real.sqrt (a₁ * b₁) + (1 - θ) * Real.sqrt (a₂ * b₂)) ^ 2 =
        θ * (1 - θ) * (Real.sqrt (a₁ * b₂) - Real.sqrt (a₂ * b₁)) ^ 2 := by
      have h1 : Real.sqrt (a₁ * b₁) ^ 2 = a₁ * b₁ := Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt (a₂ * b₂) ^ 2 = a₂ * b₂ := Real.sq_sqrt (by positivity)
      have h3 : Real.sqrt (a₁ * b₂) ^ 2 = a₁ * b₂ := Real.sq_sqrt (by positivity)
      have h4 : Real.sqrt (a₂ * b₁) ^ 2 = a₂ * b₁ := Real.sq_sqrt (by positivity)
      have hprod : Real.sqrt (a₁ * b₁) * Real.sqrt (a₂ * b₂) =
          Real.sqrt (a₁ * b₂) * Real.sqrt (a₂ * b₁) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1; ring
      have hL : (θ * Real.sqrt (a₁ * b₁) + (1 - θ) * Real.sqrt (a₂ * b₂)) ^ 2 =
          θ ^ 2 * (a₁ * b₁) + (1 - θ) ^ 2 * (a₂ * b₂) +
            2 * θ * (1 - θ) * (Real.sqrt (a₁ * b₂) * Real.sqrt (a₂ * b₁)) := by
        calc (θ * Real.sqrt (a₁ * b₁) + (1 - θ) * Real.sqrt (a₂ * b₂)) ^ 2
            = θ ^ 2 * Real.sqrt (a₁ * b₁) ^ 2 + (1 - θ) ^ 2 * Real.sqrt (a₂ * b₂) ^ 2 +
                2 * θ * (1 - θ) * (Real.sqrt (a₁ * b₁) * Real.sqrt (a₂ * b₂)) := by ring
          _ = θ ^ 2 * (a₁ * b₁) + (1 - θ) ^ 2 * (a₂ * b₂) +
                2 * θ * (1 - θ) * (Real.sqrt (a₁ * b₂) * Real.sqrt (a₂ * b₁)) := by
              rw [h1, h2, hprod]
      have hR : (Real.sqrt (a₁ * b₂) - Real.sqrt (a₂ * b₁)) ^ 2 =
          a₁ * b₂ + a₂ * b₁ - 2 * (Real.sqrt (a₁ * b₂) * Real.sqrt (a₂ * b₁)) := by
        calc (Real.sqrt (a₁ * b₂) - Real.sqrt (a₂ * b₁)) ^ 2
            = Real.sqrt (a₁ * b₂) ^ 2 + Real.sqrt (a₂ * b₁) ^ 2 -
                2 * (Real.sqrt (a₁ * b₂) * Real.sqrt (a₂ * b₁)) := by ring
          _ = a₁ * b₂ + a₂ * b₁ - 2 * (Real.sqrt (a₁ * b₂) * Real.sqrt (a₂ * b₁)) := by
              rw [h3, h4]
      rw [hL, hR]
      ring
    have hnn : 0 ≤ θ * (1 - θ) * (Real.sqrt (a₁ * b₂) - Real.sqrt (a₂ * b₁)) ^ 2 := by positivity
    linarith
  have hcs : θ * Real.sqrt (a₁ * b₁) + (1 - θ) * Real.sqrt (a₂ * b₂) ≤
      Real.sqrt ((θ * a₁ + (1 - θ) * a₂) * (θ * b₁ + (1 - θ) * b₂)) := by
    have hnn_lhs : 0 ≤ θ * Real.sqrt (a₁ * b₁) + (1 - θ) * Real.sqrt (a₂ * b₂) := by positivity
    exact (Real.le_sqrt hnn_lhs (by positivity)).mpr hcs_sq
  rw [Real.sqrt_mul ha_nn] at hcs
  have hsq1 : Real.sqrt a₁ ^ 2 = a₁ := Real.sq_sqrt ha₁
  have hsq2 : Real.sqrt a₂ ^ 2 = a₂ := Real.sq_sqrt ha₂
  have hsq3 : Real.sqrt b₁ ^ 2 = b₁ := Real.sq_sqrt hb₁
  have hsq4 : Real.sqrt b₂ ^ 2 = b₂ := Real.sq_sqrt hb₂
  have hsqa : Real.sqrt (θ * a₁ + (1 - θ) * a₂) ^ 2 = θ * a₁ + (1 - θ) * a₂ := Real.sq_sqrt ha_nn
  have hsqb : Real.sqrt (θ * b₁ + (1 - θ) * b₂) ^ 2 = θ * b₁ + (1 - θ) * b₂ := Real.sq_sqrt hb_nn
  have hm1 : Real.sqrt (a₁ * b₁) = Real.sqrt a₁ * Real.sqrt b₁ := Real.sqrt_mul ha₁ b₁
  have hm2 : Real.sqrt (a₂ * b₂) = Real.sqrt a₂ * Real.sqrt b₂ := Real.sqrt_mul ha₂ b₂
  nlinarith

/-- **Joint Convexity of the Chernoff Gap `Ψ_t(a, b) = t a + (1 - t) b - a^t b^(1 - t)`:**
For all `t ∈ (0, 1)`, `a₁, a₂, b₁, b₂ > 0`, and `θ ∈ [0, 1]`,
`Ψ_t(θ a₁ + (1 - θ) a₂, θ b₁ + (1 - θ) b₂) ≤ θ Ψ_t(a₁, b₁) + (1 - θ) Ψ_t(a₂, b₂)`.
Under Tonelli's theorem, this proves convolution contraction `Δ_{p * r_δ}^opt(s) ≤ Δ_p^opt(s)`. -/
theorem chernoff_gap_jointly_convex {t a₁ a₂ b₁ b₂ θ : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let a := θ * a₁ + (1 - θ) * a₂
    let b := θ * b₁ + (1 - θ) * b₂
    t * a + (1 - t) * b - a ^ t * b ^ (1 - t) ≤
      θ * (t * a₁ + (1 - t) * b₁ - a₁ ^ t * b₁ ^ (1 - t)) +
        (1 - θ) * (t * a₂ + (1 - t) * b₂ - a₂ ^ t * b₂ ^ (1 - t)) := by
  dsimp only
  have h1mθ : 0 ≤ 1 - θ := by linarith
  have h1mt : 0 < 1 - t := by linarith
  have ha_pos : 0 < θ * a₁ + (1 - θ) * a₂ := by
    rcases eq_or_lt_of_le hθ0 with rfl | hpos
    · simpa using ha₂
    · exact add_pos_of_pos_of_nonneg (mul_pos hpos ha₁) (mul_nonneg h1mθ (le_of_lt ha₂))
  have hb_pos : 0 < θ * b₁ + (1 - θ) * b₂ := by
    rcases eq_or_lt_of_le hθ0 with rfl | hpos
    · simpa using hb₂
    · exact add_pos_of_pos_of_nonneg (mul_pos hpos hb₁) (mul_nonneg h1mθ (le_of_lt hb₂))
  -- Equivalent to joint concavity of a^t * b^(1 - t) (2-term Hölder inequality via Young)
  suffices hconc : θ * (a₁ ^ t * b₁ ^ (1 - t)) + (1 - θ) * (a₂ ^ t * b₂ ^ (1 - t)) ≤
      (θ * a₁ + (1 - θ) * a₂) ^ t * (θ * b₁ + (1 - θ) * b₂) ^ (1 - t) by
    linarith
  have hnorm_pos : 0 < (θ * a₁ + (1 - θ) * a₂) ^ t * (θ * b₁ + (1 - θ) * b₂) ^ (1 - t) := by
    positivity
  rw [← div_le_one hnorm_pos]
  -- Young's inequality: u^t * v^(1-t) ≤ t*u + (1-t)*v for u, v > 0
  have hyoung : ∀ u v : ℝ, 0 < u → 0 < v → u ^ t * v ^ (1 - t) ≤ t * u + (1 - t) * v := by
    intro u v hu hv
    have hlog : Real.log (u ^ t * v ^ (1 - t)) ≤ Real.log (t * u + (1 - t) * v) := by
      have hlin : t * Real.log u + (1 - t) * Real.log v ≤ Real.log (t * u + (1 - t) * v) := by
        have h1 : Real.log u - Real.log (t * u + (1 - t) * v) ≤
            u / (t * u + (1 - t) * v) - 1 := by
          rw [← Real.log_div (ne_of_gt hu) (ne_of_gt (by positivity))]
          exact Real.log_le_sub_one_of_pos (by positivity)
        have h2 : Real.log v - Real.log (t * u + (1 - t) * v) ≤
            v / (t * u + (1 - t) * v) - 1 := by
          rw [← Real.log_div (ne_of_gt hv) (ne_of_gt (by positivity))]
          exact Real.log_le_sub_one_of_pos (by positivity)
        have hcomb : t * (u / (t * u + (1 - t) * v) - 1) +
            (1 - t) * (v / (t * u + (1 - t) * v) - 1) = 0 := by
          field_simp [ne_of_gt (show 0 < t * u + (1 - t) * v by positivity)]
          ring
        nlinarith
      rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hu t))
            (ne_of_gt (Real.rpow_pos_of_pos hv (1 - t))),
          Real.log_rpow hu, Real.log_rpow hv]
      exact hlin
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
  have hy1 := hyoung (a₁ / (θ * a₁ + (1 - θ) * a₂)) (b₁ / (θ * b₁ + (1 - θ) * b₂))
    (div_pos ha₁ ha_pos) (div_pos hb₁ hb_pos)
  have hy2 := hyoung (a₂ / (θ * a₁ + (1 - θ) * a₂)) (b₂ / (θ * b₁ + (1 - θ) * b₂))
    (div_pos ha₂ ha_pos) (div_pos hb₂ hb_pos)
  rw [Real.div_rpow (le_of_lt ha₁) (le_of_lt ha_pos),
      Real.div_rpow (le_of_lt hb₁) (le_of_lt hb_pos)] at hy1
  rw [Real.div_rpow (le_of_lt ha₂) (le_of_lt ha_pos),
      Real.div_rpow (le_of_lt hb₂) (le_of_lt hb_pos)] at hy2
  have hrew : (θ * (a₁ ^ t * b₁ ^ (1 - t)) + (1 - θ) * (a₂ ^ t * b₂ ^ (1 - t))) /
      ((θ * a₁ + (1 - θ) * a₂) ^ t * (θ * b₁ + (1 - θ) * b₂) ^ (1 - t)) =
      θ * (a₁ ^ t / (θ * a₁ + (1 - θ) * a₂) ^ t * (b₁ ^ (1 - t) / (θ * b₁ + (1 - θ) * b₂) ^ (1 - t))) +
      (1 - θ) * (a₂ ^ t / (θ * a₁ + (1 - θ) * a₂) ^ t * (b₂ ^ (1 - t) / (θ * b₁ + (1 - θ) * b₂) ^ (1 - t))) := by
    field_simp [ne_of_gt (Real.rpow_pos_of_pos ha_pos t), ne_of_gt (Real.rpow_pos_of_pos hb_pos (1 - t))]
  rw [hrew]
  have hsum : θ * (t * (a₁ / (θ * a₁ + (1 - θ) * a₂)) + (1 - t) * (b₁ / (θ * b₁ + (1 - θ) * b₂))) +
      (1 - θ) * (t * (a₂ / (θ * a₁ + (1 - θ) * a₂)) + (1 - t) * (b₂ / (θ * b₁ + (1 - θ) * b₂))) = 1 := by
    field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]
    ring
  nlinarith

/-- **Mixture Optimal-Lifting Dominated-Convergence Tail Majorant:**
For the Airy--Gamma convex mixture `p_η = (1 - η) p_Ai + η p_Γ`, if `K_mix ≤ η⁻¹ K_Γ`,
`K_Γ ≤ exp(s/2) K_BKM`, and `1 - K_BKM / K_mix ≤ s² J / (4 L²)`, then
`L² (K_mix - K_BKM) ≤ (J / (4 η)) * s² * exp(s/2) * K_BKM`. -/
theorem mixture_optimal_lifting_tail_bound {η s J L K_BKM K_Γ K_mix : ℝ}
    (hη : 0 < η) (hJ : 0 ≤ J) (hL : 0 < L)
    (hKB : 0 < K_BKM) (_hKG : 0 < K_Γ) (hKmix : 0 < K_mix)
    (hGamma_ub : K_Γ ≤ Real.exp (s / 2) * K_BKM)
    (hmix_ub : K_mix ≤ K_Γ / η)
    (hdelta_ub : 1 - K_BKM / K_mix ≤ s ^ 2 * J / (4 * L ^ 2)) :
    L ^ 2 * (K_mix - K_BKM) ≤ J / (4 * η) * (s ^ 2 * Real.exp (s / 2) * K_BKM) := by
  have hdiff_eq : K_mix - K_BKM = K_mix * (1 - K_BKM / K_mix) := by
    field_simp [ne_of_gt hKmix]
  have hmix_exp : K_mix ≤ Real.exp (s / 2) * K_BKM / η :=
    le_trans hmix_ub (div_le_div_of_nonneg_right hGamma_ub (le_of_lt hη))
  have h1 : K_mix - K_BKM ≤ (Real.exp (s / 2) * K_BKM / η) * (s ^ 2 * J / (4 * L ^ 2)) := by
    rw [hdiff_eq]
    have hstep1 : K_mix * (1 - K_BKM / K_mix) ≤ K_mix * (s ^ 2 * J / (4 * L ^ 2)) :=
      mul_le_mul_of_nonneg_left hdelta_ub (le_of_lt hKmix)
    have hstep2 : K_mix * (s ^ 2 * J / (4 * L ^ 2)) ≤
        (Real.exp (s / 2) * K_BKM / η) * (s ^ 2 * J / (4 * L ^ 2)) :=
      mul_le_mul_of_nonneg_right hmix_exp (by positivity)
    exact le_trans hstep1 hstep2
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg L)
  have hrew : L ^ 2 * ((Real.exp (s / 2) * K_BKM / η) * (s ^ 2 * J / (4 * L ^ 2))) =
      J / (4 * η) * (s ^ 2 * Real.exp (s / 2) * K_BKM) := by
    field_simp [ne_of_gt hL, ne_of_gt hη]
  linarith

end CLPWInfoGeom.CLPWFrontier
