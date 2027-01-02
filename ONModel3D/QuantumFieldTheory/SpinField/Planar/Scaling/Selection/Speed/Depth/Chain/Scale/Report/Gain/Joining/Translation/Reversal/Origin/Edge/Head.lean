module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Total

/-! The complete inverse history stays within a linear distance of its initial summand at a fixed volume. No derivative of the trial vector is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {X : Finset Site} {B t z : ℝ} {α : ℂ}
    {D : Record F W η θ B X} {T : Reading W} {x : ℕ → N W}

open Acceleration.Start (width_zero)
open Precision.Shuffle (splitAt)

theorem reverse_head (D : Record F W η θ B X) (x : ℕ → N W) :
    D.reverse x 0 = D.lower D.room.le (x 0) := by
  have hh {a : Wide} (he : a = θ) (ha : η.val ≤ a.val) :
      D.lower ha (x 0) = D.lower D.room.le (x 0) := by subst a; rfl
  simp [reverse,Precision.Shuffle.coefficient,Precision.Shuffle.final,
    Precision.Shuffle.evaluate,Precision.Shuffle.sign,splitAt,history]
  exact hh (show D.level 0 0 = θ from width_zero ..) _

theorem gathered_tail (D : Record F W η θ B X) {C : ℝ}
    (hC : 1 ≤ C) (hx : ∀ n, ‖x n‖ ≤ C^(X.card+n))
    (ht : D.majorant C * |t| ≤ 1/2) :
    ‖D.gathered x t - D.lower D.room.le (x 0)‖ ≤
      D.majorant C ^ X.card * (D.majorant C * |t|) * 2 := by
  have hg := zero_le_one.trans (D.majorant_one hC)
  have hr := (summable_reverse D hC hx ht).of_norm
  rw [gathered,hr.tsum_eq_zero_add,pow_zero,one_smul,reverse_head,add_sub_cancel_left]
  refine tsum_of_norm_bounded
    (hasSum_geometric_two.mul_left (D.majorant C ^ X.card * (D.majorant C * |t|))) fun i => ?_
  rw [norm_smul,norm_pow,Real.norm_eq_abs,mul_comm]
  refine (mul_le_mul_of_nonneg_right (D.reverse_bound x hC hx _)
    (pow_nonneg (abs_nonneg t) _)).trans ?_
  rw [mul_assoc,← mul_pow,pow_succ',← mul_assoc]
  have hh := mul_nonneg hg (abs_nonneg t)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh ht i)
    (mul_nonneg (pow_nonneg hg _) hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
