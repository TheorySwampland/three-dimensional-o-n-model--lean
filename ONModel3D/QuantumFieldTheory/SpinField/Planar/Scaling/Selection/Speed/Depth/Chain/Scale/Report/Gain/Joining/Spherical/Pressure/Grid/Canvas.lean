module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Labels
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word.Board

/-! Use exactly the nonempty connected subsets of the spherical mesh as graph supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid


open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

def canvas (n : ℕ) (ha : 0 ≤ A) : Canvas (Cell n) where
  live := active n A ha
  active _ hi := (active_connected _ hi).1
  point x := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),Geometry.single x⟩

abbrev Body (n : ℕ) (ha : 0 ≤ A) (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] :=
  ↥((canvas n ha).space ℝ (fun _ => G))

abbrev Cluster (n : ℕ) := Finset (Object (Cell n))

abbrev Letters (n : ℕ) (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] :=
  Word.Letter (fun _ : Finset (Cell n) => Hull G) (fun _ : Cluster n => Hull G)

theorem size (n : ℕ) : Fintype.card (Cell n) = Atlas.count n :=
  (Fintype.card_congr (Atlas.number n)).symm.trans (Fintype.card_fin _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
