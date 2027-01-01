module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Reprice
import Mathlib.Tactic.Abel

/-! A longer total-order schedule is wider at each common derivative order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Start (damp damp_bound measurable_damp width width_step width_lower
  width_upper width_zero drop Source Channel)
open Acceleration.Support (Fiber Space)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X : Finset Site}
    {η θ a b : Wide} {l k m n : ℕ}
    (D : Bare F u r X η θ B)

theorem wide (h : η.val < θ.val) (hm : m ≤ n) (hk : k ≤ m) :
    (width h m k).val ≤ (width h n k).val := by
  by_cases hd : m = 0
  · rw [show k = 0 by omega,width_zero,width_zero]
  rw [Acceleration.Start.width_val h (by omega) hk,
    Acceleration.Start.width_val h (by omega) (hk.trans hm)]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (sub_nonneg.mpr h.le) (Nat.cast_pos.mpr (by omega))
      (Nat.cast_le.mpr hm)) (Nat.cast_nonneg _)) _

theorem trade (h : η.val < θ.val) (hk : k < m) (hm : m ≤ n) :
    (θ.val-η.val)/n + ((width h n (k+1)).val - (width h m (k+1)).val) =
      ((width h n k).val - (width h m k).val) + (θ.val-η.val)/m := by
  rw [width_step h (hk.trans_le hm),width_step h hk]
  abel

theorem relax (hm : m ≤ n) (hk : k < m) (P : N (Mark F u r X)) :
    reprice F u r X (Finset Site) (wide D.room hm (show k+1 ≤ m from hk)) (D.pass n P) =
      D.pass m (reprice F u r X (Finset Site) (wide D.room hm hk.le) P) := by
  apply N.ext
  intro f
  simp only [pass,reprice,N.eval_push]
  refine congrArg (N.eval _ P) (Table.ext fun w => ?_)
  simp only [N.pull_apply,id_eq,← mul_assoc]
  rw [damp_sum _ _ _ _ (trade D.room hk hm),damp_sum _ _ _ _ rfl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare
end
