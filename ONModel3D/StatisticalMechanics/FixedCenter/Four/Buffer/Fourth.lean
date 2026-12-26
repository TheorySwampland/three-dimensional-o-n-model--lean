module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A mesh-independent fourth moment for the one-edge absolute bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer

open MeasureTheory Window Finset

variable {m : ℕ} {β Δ : ℝ}

theorem continuous_bound (β : ℝ) : Continuous (bound (m := m) β) := by
  refine (continuous_const.add (continuous_finsetSum _ fun i _ => ?_)).rexp
  exact (continuous_const.mul ((continuous_apply _).comp continuous_fst).norm).mul
    (Polar.continuous_last.comp ((continuous_apply _).comp continuous_snd)).norm

theorem fourth (hβ : 0 < β) (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ threshold β) :
    Integrable (fun x => bound β x ^ 4) (law β m Δ) ∧
    (∫ x, bound β x ^ 4 ∂law β m Δ) ≤ constant β := by
  have hi (i : Arm) (_ : i ∈ univ) := (majorant_bound hβ hΔ hm i).1
  have hs := integrable_finsetSum _ hi
  refine comparison ((continuous_bound β).pow 4).measurable (fun _ => by positivity)
    (fourth_le hβ) (hs.const_mul _) ?_
  rw [integral_const_mul, integral_finsetSum _ hi, constant]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (sum_le_card_nsmul _ _ _ (fun i _ => (majorant_bound hβ hΔ hm i).2)).trans_eq ?_
  rw [nsmul_eq_mul, card_univ, arm_card]
  norm_num

theorem integrable_bound (hβ : 0 < β) (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ threshold β) :
    Integrable (bound β) (law β m Δ) := by
  have hi := (integrable_const 1).fun_add (fourth hβ hΔ hm).1
  refine hi.mono' (continuous_bound β).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have h : 0 < bound β x := Real.exp_pos _
  rw [Real.norm_of_nonneg h.le]
  nlinarith only [sq_nonneg (bound β x ^ 2 - 1), sq_nonneg (bound β x - 1)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer
end
