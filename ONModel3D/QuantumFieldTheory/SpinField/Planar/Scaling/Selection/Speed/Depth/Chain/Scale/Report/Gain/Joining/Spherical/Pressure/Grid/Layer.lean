module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word.Original

/-! The original polynomial layer reads each occupied support on the true real coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid


open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Record
variable (q : Record n ha G)

abbrev layer := q.board.layer

def coordinate (i : Finset (Cell n)) := (canvas n ha).atSet ℝ (fun _ => G) i

theorem input (i : Finset (Cell n)) (hi : i ∈ active n A ha) (x : Body n ha G) :
    q.board.atom x i = Sum.inl ⟨i,embed G (coordinate i x)⟩ := by
  have h := (Canvas.form (fun _ : Finset (Cell n) => G)).read_extension (canvas n ha) x hi
  exact congrArg (fun z => (Sum.inl ⟨i,z⟩ : Letters n G)) h

theorem partition (x : Body n ha G) :
    q.layer.Z x = (∑ t ∈ q.layer.G.families (active n A ha),
      q.read (t.val.map (fun i => Sum.inl ⟨i,embed G (coordinate i x)⟩))).re := by
  rw [show q.layer.Z x = _ from q.board.partition x]
  refine congrArg Complex.re (sum_congr rfl fun t ht => congrArg q.read ?_)
  exact Multiset.map_congr rfl fun i hi => q.input i ((q.layer.G.mem_families.mp ht).1 hi) x

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
