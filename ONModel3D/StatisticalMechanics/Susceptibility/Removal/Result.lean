module

public import ONModel3D.StatisticalMechanics.Susceptibility.Removal.Formula

/-! At a minimal maximizer, disclosing a bridge can only decrease the signed
variance. On the diagonal equality would preserve every radius almost
surely, contradicting the exact first moment of the remaining radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Removal

open MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian
open Bridge
open Chain (variance integrable_end continuous_family family_one)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  {g : Bridge.Graph I E} {f q : I → ℝ}

theorem integrable (hq : 0 ≤ q) (f : I → ℝ) (a b : I) :
    Integrable (fun t => variance g f (t 0)) (Marked.law g q a b) := by
  simpa only [family_one] using integrable_end g hq a b (continuous_family g f 1)

theorem maximal (hq : 0 ≤ q) (hm : Bond.Minimal g q f) (a b : I) :
    ∀ᵐ t ∂Marked.law g q a b, variance g f (t 0) ≤ variance g f q := by
  filter_upwards [Marked.law_bound g a b hq] with t ht
  by_cases h : t 0 = q
  · rw [h]
  exact (hm _ ht.1 ht.2 h).le

theorem integral_le (hq : 0 ≤ q) (hm : Bond.Minimal g q f) (a b : I) :
    (∫ t, variance g f (t 0) ∂Marked.law g q a b) ≤ response g q a b * variance g f q := by
  have := Marked.law_finite g a b hq
  refine (integral_mono_ae (integrable hq f a b) (integrable_const _) (maximal hq hm a b)).trans_eq ?_
  rw [integral_const, Marked.law_real g a b hq, smul_eq_mul]

theorem integral_lt (hq : 0 ≤ q) (hm : Bond.Minimal g q f) {a : I} (ha : 0 < q a) :
    (∫ t, variance g f (t 0) ∂Marked.law g q a a) < response g q a a * variance g f q := by
  have := Marked.law_finite g a a hq
  refine lt_of_le_of_ne (integral_le hq hm a a) ?_
  intro h
  have he : ∀ᵐ t ∂Marked.law g q a a, variance g f (t 0) = variance g f q := by
    refine (integral_eq_iff_of_ae_le (integrable hq f a a)
      (integrable_const (variance g f q)) (maximal hq hm a a)).mp ?_
    rw [integral_const, Marked.law_real g a a hq, smul_eq_mul, h]
  have hh : (∫ t, t 0 a ∂Marked.law g q a a) = ∫ _t, q a ∂Marked.law g q a a := by
    refine integral_congr_ae ?_
    filter_upwards [Marked.law_bound g a a hq, he] with t ht he'
    have hr : t 0 = q := by_contra fun hne => (hm _ ht.1 ht.2 hne).ne he'
    exact congrFun hr a
  rw [integral_const, Marked.law_real g a a hq, response_self g hq, smul_eq_mul] at hh
  have hd := diagonal (g := g) hq a
  rw [hh] at hd
  linarith only [hd, sq_pos_of_pos ha]

theorem bound (hq : 0 ≤ q) (hm : Bond.Minimal g q f) (a b : I) :
    2 * Bond.change g q f a b ≤ Bond.same g q f a b := by
  rw [← sub_nonpos, formula hq]
  exact mul_nonpos_of_nonneg_of_nonpos zero_le_two (sub_nonpos.mpr (integral_le hq hm a b))

theorem strict (hq : 0 ≤ q) (hm : Bond.Minimal g q f) {a : I} (ha : 0 < q a) :
    2 * Bond.change g q f a a < Bond.same g q f a a := by
  rw [← sub_neg, formula hq]
  exact mul_neg_of_pos_of_neg zero_lt_two (sub_neg.mpr (integral_lt hq hm ha))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Removal
end
