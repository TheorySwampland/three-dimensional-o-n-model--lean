module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Cluster
import Mathlib.Tactic.Linarith

/-! The physical chart preserves normalized clustering and puts every descendant inside its actual half-cell. -/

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
open Experiment (Layout)
open Shield.Frontier.Letter.Physical (below mem_below)
open Shield.Lattice (Regular point size)
open Shield.Zoom (Cluster)

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n i₀ : ℕ} {H t : ℝ}

def coordinate (s : Spacing) (L : Layout m) (i : L.Index) :=
  axis (scale s m (L.level i)) (L.slot i)

variable {L : Layout m} {A : Finset L.Index}

theorem scale_size (s : Spacing) (m j : ℕ) :
    scale s m j = factor s m * size m 0 0 j := by
  simp [scale,size,Shield.Lattice.tick,Shield.Lattice.stride,Layout.radius_width,
    show width 0 = 1 from rfl]

theorem coordinate_eq (s : Spacing) (L : Layout m) (i : L.Index) :
    coordinate s L i = factor s m • point L 0 0 i := by
  unfold coordinate
  rw [scale_size]
  funext a
  exact mul_assoc _ _ _

theorem distance (s : Spacing) (L : Layout m) (i j : L.Index) :
    dist (coordinate s L i) (coordinate s L j) = factor s m * dist (point L 0 0 i) (point L 0 0 j) := by
  rw [coordinate_eq,coordinate_eq,dist_smul₀,Real.norm_of_nonneg (factor_pos ..).le]

theorem descendant (s : Spacing) (hL : Regular L) {i j : L.Index} (h : j ∈ below L i) :
    dist (coordinate s L j) (coordinate s L i) ≤ scale s m (L.level i)/2 := by
  rw [dist_comm,distance,scale_size,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Shield.Lattice.below_near hL (mem_below.mp h)).le
    (factor_pos ..).le

theorem cluster (s : Spacing) {l : ℕ} (hl : ∀ i ∈ A, L.level i ≤ l)
    (hd : ∀ i ∈ A, ∀ j ∈ A, dist (coordinate s L i) (coordinate s L j) ≤ scale s m l) :
    Cluster L 0 0 A l := by
  refine ⟨hl,fun x hx y hy => ?_⟩
  have h := hd x hx y hy
  rw [distance,scale_size] at h
  exact le_of_mul_le_mul_left h (factor_pos ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart
end
