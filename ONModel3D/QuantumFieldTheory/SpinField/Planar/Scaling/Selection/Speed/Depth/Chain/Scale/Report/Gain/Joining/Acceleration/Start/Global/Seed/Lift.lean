module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Gather
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Lift

/-! The projected assembly is exactly multiplication in the physical graph algebra. The empty family maps to its unit. -/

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
    {F : Frame κ}

open Spherical.Pressure
variable (M : Model F) (s : ℝ)

theorem combine_nonempty [Nonempty I] (x : I → N Graph) :
    combine M s I x = M.collect s I x := by
  apply N.ext
  intro T
  change N.eval _ (gather M s I (Registration.tensor I x)) T =
    N.eval _ (M.assemble s I (Registration.tensor I x)) T
  rw [gather,Model.assemble,N.eval_push,N.eval_push]
  exact congrArg _ (Table.ext fun _ => rfl)

theorem projected (hs : 0 < s) (r : ℝ) (x : I → N Graph) :
    Convolution.lift M hs r (combine M s I x) =
      ∏ i, Convolution.lift M hs r (x i) := by
  cases isEmpty_or_nonempty I with
  | inl hi =>
    let g : I → Graph := fun _ => vacuum
    have he : x = (fun i => M.raw s (g i)) := funext fun i => isEmptyElim i
    rw [he,combine_atom,Convolution.lift_raw_eq,Fintype.prod_empty,
      ← Convolution.project_unit M r]
    exact Convolution.atom_eq M r (by rw [Convolution.inventory_pool,Fintype.sum_empty,
      Convolution.inventory_vacuum])
  | inr hi => rw [combine_nonempty,Convolution.lift_collect]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
