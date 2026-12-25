module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near.Remainder.Monotone

/-! Passage from nondecreasing polynomials to all functions with a continuous nonnegative
derivative, arrival/remote.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Remainder

open MeasureTheory Set
open scoped NNReal Polynomial
open QuantumFieldTheory.SpinField.NonGaussian

variable {I E : Type} [Fintype I] [Fintype E] (g : Bridge.Graph I E)
  {q : I → ℝ} {a : I → ℝ≥0}

theorem exists_primitive (p : ℝ[X]) : ∃ P : ℝ[X], Polynomial.derivative P = p := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨P, rfl⟩ := hp
    obtain ⟨S, rfl⟩ := hr
    exact ⟨P + S, Polynomial.derivative_add⟩
  | monomial n c =>
    refine ⟨Polynomial.monomial (n + 1) (c / (n + 1)), ?_⟩
    rw [Polynomial.derivative_monomial, Nat.add_sub_cancel]
    congr 1
    push_cast
    exact div_mul_cancel₀ c (by positivity)

theorem integrable_pairing {h : ℝ → ℝ} (hh : Continuous h) (v w : I) :
    Integrable (fun z => legs q v w z * h (double a q z) * weigh g q z) (XY.product I) :=
  integrable_phase g (F := fun z => legs q v w z * h (double a q z))
    ((continuous_legs q v w).mul (hh.comp (continuous_double a q))) q

theorem pairing_bound (hq : 0 ≤ q) {h : ℝ → ℝ} (hh : Continuous h) (v w : I) {δ : ℝ}
    (hb : ∀ x ∈ Icc (-total a q) (total a q), |h x| ≤ δ) :
    |pairing g a q v w h| ≤ δ * ∫ z, |legs q v w z| * weigh g q z ∂XY.product I := by
  rw [pairing, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono (integrable_pairing g hh v w).abs
    ((integrable_phase g (continuous_legs q v w).abs q).const_mul δ) fun z => ?_)
  dsimp only
  rw [abs_mul, abs_mul, abs_of_nonneg (weigh_nonneg g q z), mul_comm |legs q v w z|, mul_assoc]
  refine mul_le_mul_of_nonneg_right (hb _ ?_)
    (mul_nonneg (abs_nonneg _) (weigh_nonneg g q z))
  exact abs_le.mp (abs_double_le hq z)

theorem pairing_add {h k : ℝ → ℝ} (hh : Continuous h) (hk : Continuous k) (v w : I) :
    pairing g a q v w (fun x => h x + k x) = pairing g a q v w h + pairing g a q v w k := by
  rw [pairing, pairing, pairing, ← integral_add (integrable_pairing g hh v w)
    (integrable_pairing g hk v w)]
  exact integral_congr_ae (.of_forall fun z => by ring)

variable [DecidableEq I]

theorem pairing_const (hq : 0 ≤ q) (v w : I) (c : ℝ) : pairing g a q v w (fun _ => c) = 0 := by
  have h (c : ℝ) : 0 ≤ pairing g a q v w fun _ => c := by
    have := pairing_polynomial_nonneg g (a := a) v w hq (Polynomial.C c)
      (by simpa using monotoneOn_const)
    simpa using this
  have h1 := pairing_add g (a := a) (q := q) (continuous_const (y := c))
    (continuous_const (y := -c)) v w
  have h2 : pairing g a q v w (fun _ => c + -c) = 0 := by simp [pairing]
  linarith [h c, h (-c)]

/-- Functions with a continuous nonnegative derivative. -/
theorem pairing_nonneg (hq : 0 ≤ q) (v w : I) {h h' : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (h' x) x)
    (hc : Continuous h') (h0 : ∀ x, 0 ≤ h' x) : 0 ≤ pairing g a q v w h := by
  have hh : Continuous h := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  set B := total a q with hB
  set M := ∫ z, |legs q v w z| * weigh g q z ∂XY.product I with hM
  have hB0 : 0 ≤ B := mul_nonneg zero_le_two
    (Finset.sum_nonneg fun x _ => mul_nonneg (a x).coe_nonneg (hq x))
  have hM0 : 0 ≤ M := integral_nonneg fun z => mul_nonneg (abs_nonneg _) (weigh_nonneg g q z)
  have key (ε : ℝ) (hε : 0 < ε) : -(2 * ε * B * M) ≤ pairing g a q v w h := by
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-B) B h' hc.continuousOn ε hε
    obtain ⟨P, hP⟩ := exists_primitive (p + Polynomial.C ε)
    have hPd (x : ℝ) : HasDerivAt (fun y => P.eval y) (p.eval x + ε) x := by
      have := P.hasDerivAt x
      rwa [hP, Polynomial.eval_add, Polynomial.eval_C] at this
    have hmono : MonotoneOn (fun x => P.eval x) (Icc (-B) B) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) P.continuous.continuousOn
        P.differentiable.differentiableOn fun x hx => ?_
      rw [(hPd x).deriv]
      have := (abs_lt.mp (hp x (interior_subset hx))).1
      linarith [h0 x]
    have hdiff : ∀ x ∈ Icc (-B) B, |h x + -(P.eval x) + (P.eval 0 - h 0)| ≤ 2 * ε * B := by
      intro x hx
      have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (C := 2 * ε)
        (f := fun y => h y - P.eval y) (f' := fun y => h' y - (p.eval y + ε)) (s := Icc (-B) B)
        (fun y _ => ((hd y).sub (hPd y)).hasDerivWithinAt) (fun y hy => by
          have := abs_lt.mp (hp y hy)
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith) (convex_Icc _ _)
        (show (0 : ℝ) ∈ Icc (-B) B from ⟨by linarith, hB0⟩) hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h1
      have h2 : |x| ≤ B := abs_le.mpr hx
      refine le_trans (le_of_eq ?_) (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
      congr 1
      ring
    have hk : Continuous fun x => h x + -(P.eval x) + (P.eval 0 - h 0) :=
      (hh.add P.continuous.neg).add continuous_const
    have h3 := pairing_bound g hq hk v w hdiff
    have h4 := pairing_polynomial_nonneg g (a := a) v w hq P hmono
    have hk2 : Continuous fun x => h x + -(P.eval x) + (P.eval 0 - h 0) + (h 0 - P.eval 0) :=
      hk.add continuous_const
    have h5 : pairing g a q v w h = pairing g a q v w (fun x => P.eval x) +
        (pairing g a q v w (fun x => h x + -(P.eval x) + (P.eval 0 - h 0)) +
          pairing g a q v w fun _ => h 0 - P.eval 0) := by
      rw [← pairing_add g hk continuous_const, ← pairing_add g P.continuous hk2]
      congr 1
      funext x
      ring
    rw [h5, pairing_const g hq v w]
    linarith [(abs_le.mp h3).1]
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  have h1 := key (δ / (4 * (B * M + 1))) (by positivity)
  have h2 : 2 * (δ / (4 * (B * M + 1))) * B * M < δ := by
    rw [show 2 * (δ / (4 * (B * M + 1))) * B * M = δ * (2 * (B * M)) / (4 * (B * M + 1)) by ring,
      div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg hB0 hM0]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Remainder
end
