module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Gather

/-! Transfer a bounded test of ordinary letters to the pooled spherical test with the exact multiplicative scale of each letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Projection.Registration
open Spherical.Mixed (Graph)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested tuple_tested)
open MeasureTheory Function Finset
open scoped Classical

variable {κ I E U Y : Type} [Fintype I] [MeasurableSpace E] [MeasurableSpace U]
    {F : Frame κ} {M : Model F} {s : ℝ}

open Network.Flow.Slot (Local Mass)
variable {u : ℝ} {F' : Frame κ}
    (M : Model F) (s : ℝ) (η : Wide)
    (g : I → Local F' u → Graph) (z : I → Local F' u → ℝ)
    (x : I → Mass F' u) (y : I → N Graph)
    (L : Table.Map (I → Local F' u)) (T : Table.Map Graph)

theorem joint_atom (g : I → Graph) (z : I → ℝ) :
    joint M s T (fun i => z i • M.raw s (g i)) =
      (∏ i, z i) * (M.price s (pool g) * T (pool g)) := by
  rw [joint,(combine M s I).map_smul_univ z (fun i => M.raw s (g i)),
    combine_atom,map_smul,_root_.smul_apply,smul_eq_mul,Model.raw,
    map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac]

theorem product
    (h : ∀ i (V : Table.Map (Local F' u)) (R : Table.Map Graph),
      (∀ w : Local F' u, Plain w.val →
        N.eval _ (Slot.point η w) V = N.eval _ (z i w • M.raw s (g i w)) R) →
      N.eval _ (x i) V = N.eval _ (y i) R)
    (ha : ∀ w : I → Local F' u, (∀ i, Plain (w i).val) →
      (∏ i, Slot.price F' η.val (w i).val) * L w =
        (∏ i, z i (w i)) *
          (M.price s (pool (fun i => g i (w i))) * T (pool (fun i => g i (w i))))) :
    N.eval _ (Spherical.Atlas.Experiment.product x) L = N.eval _ (combine M s I y) T := by
  let Y := {w : Local F' u // Plain w.val}
  refine replace_all (Spherical.Atlas.Experiment.reader L) (joint M s T) x y
    (fun _ (w : Y) => Slot.point η w.val) (fun i w => z i w.val • M.raw s (g i w.val))
    (Spherical.Atlas.Experiment.tested L) (joint_tested M s T) (fun i V R hh => h i V R
      (fun w hw => hh ⟨w,hw⟩)) ?_
  intro w
  refine (Spherical.Atlas.Experiment.read_atom L (η := η) (fun i => (w i).val)).trans ?_
  exact (ha _ fun i => (w i).property).trans
    (joint_atom M s T (fun i => g i (w i).val) (fun i => z i (w i).val)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
