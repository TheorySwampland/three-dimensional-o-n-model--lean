module

public import ONModel3D.StatisticalMechanics.ExternalField.Separation.Average
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A functional with zero total mass that is nonnegative on all small
penalized exponentials vanishes on every exponential. Narrow Gaussian
averages have zero mean, and their negative part is exponentially small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open Filter MeasureTheory
open PhaseDiagram
open scoped Topology

namespace Separation

variable {I X : Type*} [Fintype I] [TopologicalSpace X] [CompactSpace X]
  {F : I → C(X,ℝ)} {L : C(X,ℝ) →L[ℝ] ℝ} {r : ℝ}

theorem functional_bound (hF : ∀ i p, |F i p| ≤ 1) (h1 : L 1 = 0) (hr : 0 < r)
    (h : ∀ x : I → ℝ, (∀ i, |x i| ≤ r) → ∀ l ∈ Set.Icc 0 r, 0 ≤ L (penalized F l x))
    {y : I → ℝ} (hy : ∑ i, |y i| ≤ r/8) {s : ℝ} (hs : 1 ≤ s) (hs' : 1/(2*s) ≤ r) :
    |L (Laplace.test F y)| ≤
      2 * ‖L‖ * (∫ x : I → ℝ, majorant x) *
        (s ^ Fintype.card I * Real.exp (-(r^2/16) * s)) := by
  have hp : 0 < s := zero_lt_one.trans_le hs
  let Φ (x : I → ℝ) := L (penalized F (1/(2*s)) x)
  have hc : Continuous Φ := L.continuous.comp (continuous_penalized F _)
  have hb (x : I → ℝ) : |Φ x| ≤ ‖L‖ * Real.exp (∑ i, |x i|) :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (norm_penalized_le hF (by positivity) x) (norm_nonneg _))
  have hz : ∫ x, bell s x * Φ x = 0 := by
    have he := integral_functional hF hs L 0
    simpa only [sub_zero,Laplace.test_zero,h1,mul_zero] using he
  have ht := tail_bound hc hs hr hy hb (fun x hx => h x hx _ ⟨by positivity,hs'⟩) hz
  rw [integral_functional hF hs L y,abs_mul] at ht
  have hm := one_le_mass (I := I) hs
  have hn : 0 ≤ s ^ Fintype.card I := pow_nonneg hp.le _
  have hm' : 0 ≤ mass I s := nonneg_of_mul_nonneg_right (zero_le_one.trans hm) (by positivity)
  rw [abs_of_nonneg hm'] at ht
  calc
    _ ≤ (s ^ Fintype.card I * mass I s) * |L (Laplace.test F y)| :=
      le_mul_of_one_le_left (abs_nonneg _) hm
    _ = s ^ Fintype.card I * (mass I s * |L (Laplace.test F y)|) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left ht hn
    _ = _ := by
      rw [show -(r^2/16) * s = -(s * r^2/16) by ring]
      ring

theorem vanish_small (hF : ∀ i p, |F i p| ≤ 1) (h1 : L 1 = 0) (hr : 0 < r)
    (h : ∀ x : I → ℝ, (∀ i, |x i| ≤ r) → ∀ l ∈ Set.Icc 0 r, 0 ≤ L (penalized F l x))
    {y : I → ℝ} (hy : ∑ i, |y i| ≤ r/8) : L (Laplace.test F y) = 0 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (Fintype.card I : ℝ) (r^2/16)
    (by positivity)).const_mul (2 * ‖L‖ * ∫ x : I → ℝ, majorant x)
  simp only [Real.rpow_natCast,mul_zero] at ht
  apply abs_nonpos_iff.mp
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (1/(2*r))] with s hs hs'
  refine functional_bound hF h1 hr h hy hs ?_
  have hp : 0 < s := zero_lt_one.trans_le hs
  rw [div_le_iff₀ (by positivity)] at hs' ⊢
  linarith

theorem vanish (hF : ∀ i p, |F i p| ≤ 1) (h1 : L 1 = 0) (hr : 0 < r)
    (h : ∀ x : I → ℝ, (∀ i, |x i| ≤ r) → ∀ l ∈ Set.Icc 0 r, 0 ≤ L (penalized F l x)) :
    ∀ y, (∀ i, y i ∈ Set.Icc 0 (r/(8*(Fintype.card I+1)))) → L (Laplace.test F y) = 0 := by
  intro y hy
  apply vanish_small hF h1 hr h
  have hn : (0:ℝ) < Fintype.card I + 1 := by positivity
  calc
    _ ≤ ∑ _i : I, r/(8*(Fintype.card I+1)) :=
      Finset.sum_le_sum fun i _ => (abs_of_nonneg (hy i).1).trans_le (hy i).2
    _ = (Fintype.card I : ℝ)/(Fintype.card I+1) * (r/8) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      field_simp
    _ ≤ 1 * (r/8) := mul_le_mul_of_nonneg_right
      ((div_le_one hn).mpr (by linarith)) (by positivity)
    _ = r/8 := one_mul _

end Separation

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
