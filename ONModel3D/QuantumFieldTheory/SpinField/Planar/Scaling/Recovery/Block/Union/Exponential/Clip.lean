module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fourth exponential moment controls the squared error made by
clipping an exponential at height K. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Exponential

open MeasureTheory Real

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {X : Ξ → ℝ} {K C : ℝ}

theorem fourth (x : ℝ) : exp (2 * |x|)^2 = exp (4 * |x|) := by
  rw [sq,← Real.exp_add]
  congr 1
  ring

theorem memLp (hX : Measurable X)
    (hi : Integrable (fun ξ => exp (4 * |X ξ|)) ρ) :
    MemLp (fun ξ => exp (X ξ)) 2 ρ := by
  refine (memLp_two_iff_integrable_sq hX.exp.aestronglyMeasurable).mpr ?_
  refine hi.mono' (hX.exp.pow_const 2).aestronglyMeasurable (.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),sq,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [le_abs_self (X ξ),abs_nonneg (X ξ)])

theorem tail (hK : 1 ≤ K) (x : ℝ) :
    K * (exp x - min (exp x) K)^2 ≤ exp (4 * |x|) := by
  rcases le_total (exp x) K with h|h
  · rw [min_eq_left h,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact (Real.exp_pos _).le
  rw [min_eq_right h]
  have hk := zero_le_one.trans hK
  have he : K ≤ exp x ^ 2 :=
    h.trans (le_self_pow₀ (hK.trans h) (by decide : 2 ≠ 0))
  refine (mul_le_mul he (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self _ hk) 2)
    (sq_nonneg _) (sq_nonneg _)).trans ?_
  rw [sq,← Real.exp_add,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [le_abs_self x])

theorem loss (hX : Measurable X) (hi : Integrable (fun ξ => exp (4 * |X ξ|)) ρ)
    (hm : (∫ ξ, exp (4 * |X ξ|) ∂ρ) ≤ C) (hK : 1 ≤ K) :
    (∫ ξ, (exp (X ξ) - min (exp (X ξ)) K)^2 ∂ρ) ≤ C / K := by
  have hk := zero_lt_one.trans_le hK
  let Z := fun ξ => K * (exp (X ξ) - min (exp (X ξ)) K)^2
  have hz : Measurable Z :=
    measurable_const.mul ((hX.exp.sub (hX.exp.min measurable_const)).pow_const 2)
  have hint : Integrable Z ρ :=
    hi.mono' hz.aestronglyMeasurable (.of_forall fun ξ =>
      (Real.norm_of_nonneg (mul_nonneg hk.le (sq_nonneg _))).trans_le (tail hK _))
  rw [le_div_iff₀ hk,mul_comm,← integral_const_mul]
  exact (integral_mono hint hi fun ξ => tail hK (X ξ)).trans hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Exponential
