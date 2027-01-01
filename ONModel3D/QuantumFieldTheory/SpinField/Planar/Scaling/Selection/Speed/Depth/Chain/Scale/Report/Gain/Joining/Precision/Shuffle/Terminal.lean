module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Adjust

/-! Taking the completed tag and dropping to the final width removes the schedule dependence. -/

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
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Source F u r θ V)
    (I : Inputs V (N (Mark F u r X))) (v : V)

theorem project_reprice (ha : η.val ≤ a.val) (hab : a.val ≤ b.val) (P : N (Mark F u r X)) :
    drop F u r X ha (project F u r X (reprice F u r X (Finset Site) hab P)) =
      drop F u r X (ha.trans hab) (project F u r X P) := by
  apply N.ext
  intro f
  simp only [drop,project,reprice,N.eval_push]
  refine congrArg (N.eval _ P) (Table.ext fun w => ?_)
  simp only [N.pull_apply,id_eq]
  rw [mul_left_comm,← mul_assoc (damp F _ _),
    damp_sum _ _ _ _ (sub_add_sub_cancel b.val a.val η.val)]

theorem Natural.read (h : D.Natural) (hm : m ≤ n) (hk : k ≤ m) (l j : ℕ) :
    (D.recipe S).read n k (Seed.jet (D.operation n) (I l) k j (fun _ => v)) =
      (D.recipe S).read m k (Seed.jet (D.operation m) (I l) k j (fun _ => v)) := by
  rw [← Natural.jet D I v h hm hk l j]
  exact (project_reprice (width_lower D.room _ _) _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare
end
