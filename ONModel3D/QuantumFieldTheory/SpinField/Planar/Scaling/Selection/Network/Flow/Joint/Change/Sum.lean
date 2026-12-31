module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Gather
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Sum the arms with an energy-three weight and the powers of
the inverse period. The factor two cancels the geometric discount
on the sequence of columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Room

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide} (h : Room F u η γ)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
local notation "W" => Mass F u

def armTerm (n : ℕ) : ℝ →L[ℝ] W →L[ℝ] W :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight ((2:ℝ)^n • h.advance n)

theorem armTerm_bound (n : ℕ) : ‖h.armTerm n‖ ≤ (2:ℝ)^n * budget F n := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (budget_nonneg _ _))
    fun x => ?_
  change ‖x • ((2:ℝ)^n • h.advance n)‖ ≤ _
  erw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2^n),mul_comm ‖x‖]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.advance_norm n) (by positivity)) (norm_nonneg _)

theorem budget_sum (F : Frame κ) : Summable fun n => (2:ℝ)^n * budget F n := by
  have h₀ := (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2 * (1/4)) (by norm_num)).mul_left
    (F.ratio.val^3 * max 1 F.cost * Real.exp 2)
  exact h₀.congr fun n => by rw [budget,mul_pow,mul_left_comm]

def armSum : Seq (Column G W) →L[ℝ] Column G W :=
  gather h.armTerm_bound (budget_sum F) 1

set_option maxHeartbeats 500000 in
theorem armSum_powers [CompleteSpace G] (c : Column G W) {L : G →L[ℝ] G} (hL : |(1/2:ℝ)| * ‖L‖ < 1) :
    HasSum (fun n => (h.advance n).comp (c.comp (L^(n+1))))
      (h.armSum (Flow.spread c (powers (1/2) L))) := by
  refine (gather_apply h.armTerm_bound (budget_sum F) 1
    (Flow.spread c (powers (1/2) L))).congr_fun fun n => ?_
  have he : h.armTerm n 1 = (2:ℝ)^n • h.advance n := one_smul ℝ _
  rw [he,Flow.spread_apply,powers_apply hL,ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,smul_smul,← mul_pow]
  norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Room
end
