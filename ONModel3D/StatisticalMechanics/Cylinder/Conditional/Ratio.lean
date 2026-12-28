module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Source
public import Mathlib.Analysis.Calculus.DSlope
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Sphere
import Mathlib.Tactic

/-! After integrating one sign the divided hyperbolic tangent is continuous, including at a vanishing hidden coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset
open FixedCenter.Large.Sign (flip unit)
open Sign (axis action interaction)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h : ℝ} {p : Site →+ T} {c : Fin N}

open Real

def ratio (x : ℝ) := dslope sinh 0 x / cosh x

theorem continuous_ratio : Continuous ratio := by
  refine Continuous.div (continuous_iff_continuousAt.mpr fun x => ?_) continuous_cosh
    (fun x => (cosh_pos x).ne')
  by_cases hx : x = 0
  · subst x
    exact continuousAt_dslope_same.mpr (hasDerivAt_sinh 0).differentiableAt
  · exact (continuousAt_dslope_of_ne hx).mpr continuous_sinh.continuousAt

theorem mul_ratio (x : ℝ) : x * ratio x = tanh x := by
  have h := sub_smul_dslope sinh 0 x
  rw [sub_zero, smul_eq_mul, sinh_zero, sub_zero] at h
  rw [ratio, ← mul_div_assoc, h, tanh_eq_sinh_div_cosh]

theorem ratio_abs (x : ℝ) : |ratio x| ≤ 1 := by
  by_cases hx : x = 0
  · subst x
    simp [ratio, dslope_same, (hasDerivAt_sinh 0).deriv]
  · have h : |sinh x| ≤ |x| * cosh x := by
      rw [abs_sinh, ← cosh_abs x]
      exact FixedCenter.Large.Sign.sinh_le _ (abs_nonneg x)
    apply le_of_mul_le_mul_left _ (abs_pos.mpr hx)
    rw [mul_one, ← abs_mul, mul_ratio, tanh_eq_sinh_div_cosh, abs_div,
      abs_of_pos (cosh_pos x), div_le_iff₀ (cosh_pos x)]
    exact h

theorem ratio_neg (x : ℝ) : ratio (-x) = ratio x := by
  by_cases hx : x = 0
  · simp [hx]
  apply mul_left_cancel₀ hx
  rw [mul_ratio, ← neg_neg (x * ratio (-x)), ← neg_mul, mul_ratio, tanh_neg, neg_neg]

theorem ratio_scaled (ε : ℤˣ) (x : ℝ) : ratio (unit ε * x) = ratio x := by
  rcases FixedCenter.Large.Sign.unit_eq ε with h | h
  · rw [h, one_mul]
  · rw [h, neg_one_mul, ratio_neg]

def response (β : ℝ) (p : Site →+ T) (h : ℝ) (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :=
  source β p h i σ ε * ratio (axis σ i * source β p h i σ ε)

def weight (β : ℝ) (p : Site →+ T) (h : ℝ) (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :=
  source β p h i σ ε * response β p h i σ ε

theorem response_eq (β : ℝ) (p : Site →+ T) (h : ℝ) (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :
    axis σ i * response β p h i σ ε = tanh (axis σ i * source β p h i σ ε) := by
  rw [response, ← mul_assoc, mul_ratio]

theorem continuous_response (β : ℝ) (p : Site →+ T) (h : ℝ) (i : T) (ε : T → ℤˣ) :
    Continuous fun σ : T → Spin N => response β p h i σ ε :=
  (continuous_source β p h i ε).mul (continuous_ratio.comp
    (((continuous_apply i).comp Sign.continuous_axis).mul (continuous_source β p h i ε)))

theorem continuous_weight (β : ℝ) (p : Site →+ T) (h : ℝ) (i : T) (ε : T → ℤˣ) :
    Continuous fun σ : T → Spin N => weight β p h i σ ε :=
  (continuous_source β p h i ε).mul (continuous_response β p h i ε)

theorem response_le (hb : 0 ≤ β) (hh : |h| ≤ 1) (p : Site →+ T) (i : T)
    (σ : T → Spin N) (ε : T → ℤˣ) : |response β p h i σ ε| ≤ scale β := by
  rw [response, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (ratio_abs _)).trans (source_le hb hh p i σ ε)

theorem weight_reading (N : ℕ+) (hb : 0 ≤ β) (hh : |h| ≤ 1) (p : Site →+ T) (i : T) :
    Reading (weight (N := N) β p h i) (near p i) (scale β ^ 2) := by
  refine ⟨continuous_weight _ _ _ _, fun σ => ⟨fun ε => ?_, fun ε δ hδ => ?_⟩⟩
  · rw [weight, abs_mul, sq]
    exact mul_le_mul (source_le hb hh p i σ ε) (response_le hb hh p i σ ε)
      (abs_nonneg _) (scale_nonneg hb)
  · simp only [weight, response, ((source_reading N hb hh p i).valid σ).read ε δ hδ]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
