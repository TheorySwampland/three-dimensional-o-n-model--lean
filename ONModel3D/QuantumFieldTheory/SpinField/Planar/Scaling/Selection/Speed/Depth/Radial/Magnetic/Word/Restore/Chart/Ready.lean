module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Convert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Disjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ancestor.Integer

/-! All readings use one spatial box for the lower inputs. A single annulus has a bounded price even inside the common arrangement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart

open Finset Filter Critical
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Network.Diagram (radius_triangle radius_distance_comm)
open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (axis axis_dist)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical
open Shield.Cascade
open Shield.Cascade.Placement (mesh shell)
open Shield.Frontier.Letter.Physical
open Shield.Zoom (Cluster)
open Shield.Lattice (Regular point size)
open Experiment (Layout)
attribute [local instance 2000] indexDecidable stopDecidable

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n i₀ : ℕ} {H t : ℝ}
variable [Fintype I] (C : Chart m n H t p d)
variable {L : Layout m} {A : Finset L.Index}

open Ancestor (names)

structure Ready (ht : 100 ≤ t) (i₀ r : ℕ) (K : ℝ)
    (a : Placement.Layout A (spacing m n i₀) (label p d) (sizeAt p d ht)
      (C.level i₀) C.u C.z) : Prop where
  nodes : ∀ x ∈ A, ∃ z, x = Sum.inr z
  apart : (A : Set L.Index).Pairwise fun i j => Disjoint (below L i) (below L j)
  inside : Stationary.Interior A r
  grouped : Cluster L 0 0 A (C.apex i₀)
  cost : ((names L 0 (C.apex i₀) A).card:ℝ) ≤ K * (bill p + Real.log t * (∑ i, d i : ℕ))
  only : ∀ i, ∃ l ≥ 1, Cluster L 0 0 (a.only i) l ∧ ((names L 0 l (a.only i)).card:ℝ) ≤ K

theorem apex_pos (i₀ : ℕ) : 1 ≤ C.apex i₀ := Nat.succ_pos _

theorem mesh_eq (i₀ : ℕ) (i : Position d) :
    Placement.mesh (spacing m n i₀) m (C.level i₀ i) = C.a (C.depth i) :=
  C.shifted i₀ (C.depth i)

omit [Fintype I] in
theorem size_ratio (ht : 100 ≤ t) (i : Position d) :
    (sizeAt p d ht i).val / 10 = reach p d t i := by
  change 10 * reach p d t i / 10 = _
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart
end
