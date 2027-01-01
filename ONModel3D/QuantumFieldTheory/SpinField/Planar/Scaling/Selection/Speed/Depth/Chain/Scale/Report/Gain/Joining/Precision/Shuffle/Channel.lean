module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Width

/-! The registered insertion commutes with changing the common width schedule. -/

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

theorem Natural.channel (h : D.Natural) (hx : X.card ≤ m) (hm : m ≤ n)
    (hk : k < m) (i : ℕ) (P : N (Mark F u r X)) :
    reprice F u r X (Finset Site) (wide D.room hm (show k+1 ≤ m from hk))
        ((D.channel (hx.trans hm) (hk.trans_le hm) i).push P) =
      (D.channel hx hk i).push (reprice F u r X (Finset Site) (wide D.room hm hk.le) P) := by
  apply N.ext
  intro f
  simp only [reprice,N.eval_push,Channel.push_eval]
  refine congrArg (N.eval _ P) (Table.ext fun w => ?_)
  rw [N.pull_apply]
  let d := (width D.room n k).val - (width D.room m k).val
  let J := reprice F u r X (Finset Site) (wide D.room hm (show k+1 ≤ m from hk))
  change N.eval _ (J (damp F ((θ.val-η.val)/n) w.2.val •
    D.visit (width D.room n (k+1)) i w)) f =
    damp F d w.2.val * N.eval _ (damp F ((θ.val-η.val)/m) w.2.val •
      D.visit (width D.room m (k+1)) i w) f
  rw [map_smul,show J _ = _ from Natural.visit D h (width_lower ..)
    (wide D.room hm (show k+1 ≤ m from hk)) (width_upper ..) i w,
    smul_smul,damp_sum _ _ _ _ (trade D.room hk hm),← damp_sum _ _ _ _ rfl,
    map_smul,_root_.smul_apply,map_smul,_root_.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare
end
