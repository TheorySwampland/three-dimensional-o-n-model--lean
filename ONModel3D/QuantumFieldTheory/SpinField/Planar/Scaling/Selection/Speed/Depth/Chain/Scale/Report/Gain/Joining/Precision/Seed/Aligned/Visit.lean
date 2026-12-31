module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Aligned.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Movement

/-! Translate one visit and the relaxation that precedes it. The same
intermediate set is used by the position kernel and the label update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space slide displace measurable_slide)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y : Finset Site} {z : Site}
    {η θ : Wide} {n k l m : ℕ}

open Acceleration.Start (Channel damp damp_translate width)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Letter.Period.Magnetic.Placement renaming translate → moveGraph

namespace Bare
variable {e : Register.shift z X = Y} {D : Bare F u r X η θ B} {E : Bare F u r Y η θ B}

theorem Covariant.visit_slide (h : Covariant e D E) (a : Wide) (i : ℕ) (w : Mark F u r X) :
    E.visit a i (relabel e w) = transmit e (D.visit a i w) := by
  apply N.ext
  intro f
  simp only [visit,transmit,relabel,h a i,N.eval_reindex]
  refine congrArg (N.eval _ (D.run a i w.2)) (Table.ext fun p => ?_)
  simp only [N.pre_apply,track_slide]

theorem pass_slide (e : Register.shift z X = Y) (D : Bare F u r X η θ B)
    (E : Bare F u r Y η θ B) (n : ℕ) (μ : N (Mark F u r X)) :
    E.pass n (transmit e μ) = transmit e (D.pass n μ) := by
  apply N.ext
  intro f
  simp only [pass,transmit,N.eval_push,N.eval_reindex]
  refine congrArg (N.eval _ μ) (Table.ext fun w => ?_)
  rw [N.pre_apply,N.pull_apply,N.pull_apply,N.pre_apply]
  exact congrArg (fun d => d * f (relabel e w)) (damp_translate _ _ _ _)

theorem Covariant.channel_slide (h : Covariant e D E) (hx : X.card ≤ n) (hy : Y.card ≤ n)
    (hk : k < n) (i : ℕ) (μ : N (Mark F u r X)) :
    (E.channel hy hk i).push (transmit e μ) = transmit e ((D.channel hx hk i).push μ) := by
  apply N.ext
  intro f
  simp only [Channel.push_eval,transmit,N.eval_reindex]
  refine congrArg (N.eval _ μ) (Table.ext fun w => ?_)
  rw [N.pre_apply]
  let a := width D.room n (k+1)
  let d := (θ.val-η.val)/(n:ℝ)
  change N.eval _ (damp F d (moveGraph (r • embed z) w.2.val) • E.visit a i (relabel e w)) f =
    N.eval _ (damp F d w.2.val • D.visit a i w) (N.pre (relabel e) (measurable_relabel e) f)
  rw [damp_translate,h.visit_slide,← map_smul]
  rfl

end Bare

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
