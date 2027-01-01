module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Part

/-! The letter sum in the narrow carrier gives exactly the original unmarked packet after extension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Geometry Packet output size)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic (N)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r H δ q K : ℝ}
    {a m : ℕ} {X Y Z : Finset Site} {D S V : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide)

open Translation.Packet (choices mem_choices)

theorem extend_part (q : ℝ) (x : Bundle.Pair F u r) (hc : Register.Cluster m H D)
    (he : output m D = Y) :
    Bundle.extend F r g.room Y (part g η q x hc he) =
      cast (congrArg (Space F u r) he) (Cluster.merge g η hc.1 q (fun _ => x)) := by
  subst Y
  rfl

theorem unmarked {ι : Type} [Fintype ι] (q : ℝ) (x : Bundle.Pair F u r)
    (f : ↥(choices m H S Y) → ι → Space F (r*(1/2+δ)) r Y)
    (h : ∀ i, ∑ c, f i c = part g η q x (mem_choices.mp i.property).2.1
      (mem_choices.mp i.property).2.2) :
    Bundle.extend F r g.room Y (∑ c, ∑ i, f i c) =
      ∑ i : ↥(choices m H S Y), Cluster.selected g η q x i := by
  rw [sum_comm,map_sum]
  exact sum_congr rfl fun i _ => (congrArg (Bundle.extend F r g.room Y) (h i)).trans
    (extend_part g η q x _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end
