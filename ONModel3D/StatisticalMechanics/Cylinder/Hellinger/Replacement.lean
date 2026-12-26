module

public import ONModel3D.StatisticalMechanics.Cylinder.Hellinger.Test
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import Mathlib.Tactic

/-! Two applications of Cauchy control the effect of replacing both
amplitudes. Only the second norm and the first replacement norm are needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Hellinger

open Filter MeasureTheory Real
open scoped Topology BoundedContinuousFunction


open QuantumFieldTheory.SpinField.OrderedPhase.Wick (abs_integral_mul_le_sqrt)

variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} {s t p q : Z → ℝ}

theorem square_sub (hs : MemLp s 2 ρ) (hp : MemLp p 2 ρ) :
    (∫ x, (s x - p x) ^ 2 ∂ρ) = (∫ x, s x ^ 2 ∂ρ) -
      2 * (∫ x, s x * p x ∂ρ) + ∫ x, p x ^ 2 ∂ρ := by
  have him := (pair_int hs hp).const_mul (2:ℝ)
  have he (x) : (s x - p x)^2 = s x ^ 2 - 2 * (s x * p x) + p x ^ 2 := by ring
  simp_rw [he]
  rw [integral_add (hs.integrable_sq.sub' him) hp.integrable_sq,
    integral_sub hs.integrable_sq him, integral_const_mul]

theorem pair_sub (hs : MemLp s 2 ρ) (ht : MemLp t 2 ρ) (hp : MemLp p 2 ρ) (hq : MemLp q 2 ρ) :
    (∫ x, s x * t x ∂ρ) - (∫ x, p x * q x ∂ρ) =
      (∫ x, (s x - p x) * t x ∂ρ) + ∫ x, p x * (t x - q x) ∂ρ := by
  simp_rw [sub_mul, mul_sub]
  rw [integral_sub (pair_int hs ht) (pair_int hp ht),
    integral_sub (pair_int hp ht) (pair_int hp hq)]
  abel

theorem replace (hs : MemLp s 2 ρ) (ht : MemLp t 2 ρ) (hp : MemLp p 2 ρ) (hq : MemLp q 2 ρ)
    (hnt : (∫ x, t x ^ 2 ∂ρ) = 1) (hnp : (∫ x, p x ^ 2 ∂ρ) ≤ 4) :
    |(∫ x, s x * t x ∂ρ) - (∫ x, p x * q x ∂ρ)| ≤
      √(∫ x, (s x - p x)^2 ∂ρ) + 2 * √(∫ x, (t x - q x)^2 ∂ρ) := by
  rw [pair_sub hs ht hp hq]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_integral_mul_le_sqrt (hs.sub hp).integrable_sq ht.integrable_sq).trans_eq ?_
    rw [hnt, sqrt_one, mul_one]
    rfl
  refine (abs_integral_mul_le_sqrt hp.integrable_sq (ht.sub hq).integrable_sq).trans ?_
  exact mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr ⟨by norm_num,by norm_num; exact hnp⟩)
    (sqrt_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Hellinger
end
