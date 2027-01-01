module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Actual

/-! On a fixed initial slice every positive internal input order vanishes. The marked activation history then agrees term by term with the insertion program. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Source drop width_lower)
open Precision
open Precision.Seed (Bare Mark Inputs)
open scoped Classical Topology

variable {κ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {η θ : Wide} {u r B : ℝ} {X : Finset Site}
    (D : Bare F u r X η θ B) (S : Source F u r θ V)
    (P : Inputs V (N (Mark F u r X))) (v : V)

theorem marked_history (hP : ∀ l j, j ≠ 0 → P l j = 0) (n l k j : ℕ) :
    (marked D).history (fun l => P l 0 (fun _ => v)) n l k j =
      Shuffle.program (D.operation n) P v l k j := by
  induction k generalizing j with
  | zero =>
    simp only [history,Shuffle.program,Seed.jet]
    by_cases h : j = 0
    · rw [h,ite_eq_left rfl]
    rw [ite_eq_right h,hP l j h]
    rfl
  | succ k ih =>
    simp only [history,Shuffle.advance,Shuffle.splitAt,ih,Shuffle.program,Seed.next,marked_operation]

theorem marked_exit (n k : ℕ) (x : N (Mark F u r X)) :
    Seed.project F u r X ((marked D).exit n k x) = (D.recipe S).read n k x := by
  change Seed.project F u r X ((marked D).lower
    (show η.val ≤ ((marked D).level n k).val from width_lower ..) x) = _
  apply N.ext
  intro f
  simp only [lower,Seed.project,Bare.recipe,ContinuousLinearMap.comp_apply,drop,N.eval_push]
  refine congrArg _ (Table.ext fun w => ?_)
  rw [N.pull_apply,N.pull_apply,N.pull_apply,N.pull_apply,id_eq,mul_left_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
