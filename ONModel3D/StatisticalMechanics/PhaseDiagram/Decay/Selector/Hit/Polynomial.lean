module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Weight.Chain
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Weight.Uniform
import Mathlib.Tactic

/-! A polynomial approximation to the squared direction of a complex Gaussian.
The law of the squared norm with a factor of the squared norm is the same
`t * exp (-t)` law as for the selector. We use its reciprocal approximation.
The first number below is the mean square error under the unweighted law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open MeasureTheory Polynomial
open Weight (law orders integral_polynomial moment)

def penalty (P : ℝ[X]) : ℝ[X] := X * P ^ 2 - C 2 * P

theorem eval_penalty (P : ℝ[X]) (t : ℝ) : (penalty P).eval t = t * P.eval t ^ 2 - 2 * P.eval t := by
  simp [penalty]

theorem young {r : ℝ} (hr : 0 < r) (t d : ℝ) : t * d ≤ r * t ^ 2 + r⁻¹ * d ^ 2 := by
  apply le_of_mul_le_mul_left _ hr
  rw [mul_add, ← mul_assoc r r⁻¹, mul_inv_cancel₀ hr.ne', one_mul]
  nlinarith [sq_nonneg (r * t - d), sq_nonneg d, sq_nonneg (r * t)]

theorem penalty_le {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (p : ℝ) :
    t * p ^ 2 - 2 * p ≤ -(t + r ^ 2)⁻¹ + 2 * |p - (t + r ^ 2)⁻¹| +
      (r * t ^ 2 + r⁻¹ * |p - (t + r ^ 2)⁻¹| ^ 4) := by
  let g := (t + r ^ 2)⁻¹
  have hg : 0 ≤ g := by unfold g; positivity
  have h1 : t * g ≤ 1 := by
    rw [show g = (t + r ^ 2)⁻¹ from rfl, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have h2 : -((1 - t * g) * (p - g)) ≤ |p - g| := by
    rw [← mul_neg]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs _) (sub_nonneg.mpr h1)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (by positivity)))
  have h3 := young hr t ((p - g) ^ 2)
  rw [← pow_mul, show 2 * 2 = 4 by decide] at h3
  change _ ≤ -g + 2 * |p - g| + (r * t ^ 2 + r⁻¹ * |p - g| ^ 4)
  rw [Even.pow_abs (by decide : Even 4)]
  linarith [mul_le_mul_of_nonneg_right h1 hg]

/-- Small error and a sharp upper bound for the response of the test. -/
theorem exists_test {r : ℝ} (hr : 0 < r) : ∃ P : ℝ[X],
    1 + orders (penalty P) ≤ 11 * r ∧ orders (X * P) ≤ 1 + 7 * r := by
  have hk : 0 < r ^ 2 := by positivity
  obtain ⟨P, J, hP⟩ := Weight.exists_weight hk (by norm_num : (0:ℝ) < 2)
    (lt_min hr hk) 4
  have h1 := Weight.growth_law (B := 2) le_rfl J
  let d (t : ℝ) := |P.eval t - (t + r ^ 2)⁻¹|
  obtain ⟨hi₁, he₁⟩ := hP law h1 1 le_rfl (by decide)
  simp only [pow_one] at hi₁ he₁
  have hd : Integrable d law := hi₁
  have he : ∫ t, d t ∂law ≤ r := he₁.trans (min_le_left _ _)
  have h2 (s : ℕ) (hs : 1 ≤ s) (hs' : s ≤ 4) :
      Integrable (fun t => r * t ^ 2 + r⁻¹ * d t ^ s) law ∧
        (∫ t, r * t ^ 2 + r⁻¹ * d t ^ s ∂law) ≤ 7 * r := by
    obtain ⟨hi, hb⟩ := hP law h1 s hs hs'
    have ha : Integrable (fun t : ℝ => r * t ^ 2) law := (moment 2).1.const_mul _
    have hc : Integrable (fun t => r⁻¹ * d t ^ s) law := hi.const_mul _
    refine ⟨ha.add hc, ?_⟩
    rw [integral_add ha hc, integral_const_mul, integral_const_mul, (moment 2).2]
    have hh : (∫ t, d t ^ s ∂law) ≤ r ^ 2 := hb.trans (min_le_right _ _)
    have hh' := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hr.le)
    rw [sq, inv_mul_cancel_left₀ hr.ne'] at hh'
    norm_num [Nat.factorial]
    linarith
  have h3 := h2 4 (by decide) le_rfl
  have h4 := h2 2 (by decide) (by decide)
  refine ⟨P, ?_, ?_⟩
  · have hg : Integrable (fun t => -(t + r ^ 2)⁻¹) law := (Weight.weight_integrable hk).neg
    have h₀ : Integrable (fun t => 2 * d t) law := hd.const_mul 2
    have h5 : orders (penalty P) ≤ -Weight.level (r ^ 2) + 2 * (∫ t, d t ∂law) +
        (∫ t, r * t ^ 2 + r⁻¹ * d t ^ 4 ∂law) := by
      rw [← (integral_polynomial _).2, Weight.level, ← integral_neg, ← integral_const_mul,
        ← integral_add hg h₀, ← integral_add (hg.fun_add h₀) h3.1]
      refine integral_mono_ae (integral_polynomial _).1 ((hg.add h₀).add h3.1) ?_
      filter_upwards [h1.half] with t ht
      rw [eval_penalty]
      exact penalty_le hr ht _
    have h6 := (Weight.level_bounds hk).1
    rw [Real.sqrt_sq hr.le] at h6
    linarith [h3.2]
  · have h0 := (moment 0).1
    have h1' := (moment 0).2
    simp only [pow_zero] at h0 h1'
    have hconst : (∫ _ : ℝ, (1 : ℝ) ∂law) = 1 := h1'.trans (by norm_num)
    have h5 : orders (X * P) ≤ 1 + ∫ t, r * t ^ 2 + r⁻¹ * d t ^ 2 ∂law := by
      rw [← (integral_polynomial _).2, ← hconst, ← integral_add h0 h4.1]
      refine integral_mono_ae (integral_polynomial _).1 (h0.add h4.1) ?_
      filter_upwards [h1.half] with t ht
      rw [eval_mul, eval_X]
      have h6 : t * (t + r ^ 2)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        nlinarith
      have h7 := (mul_le_mul_of_nonneg_left (le_abs_self _) ht : t * (P.eval t - (t + r ^ 2)⁻¹) ≤
        t * d t).trans (young hr _ _)
      linarith
    exact h5.trans (add_le_add_right h4.2 _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
