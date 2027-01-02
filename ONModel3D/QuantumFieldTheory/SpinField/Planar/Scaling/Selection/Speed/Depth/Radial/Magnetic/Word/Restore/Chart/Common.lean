module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost.Location
import Mathlib.Tactic.Linarith

/-! The chosen top level already covers the physical diameter of the full set of annular marks, simultaneously at every shell depth. -/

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
variable {C} (h : C.Present i₀ L)

theorem distance_bound {v w : Position d} (ht : 100 ≤ t) {x y : Point 2}
    (hx : x ∈ band p d t v) (hy : y ∈ band p d t w) :
    dist x y ≤ 3*diameterAt p := by
  have hr (i : I) : (p i).R ≤ diameterAt p := Network.Volume.size_le
    (fun j => (p j).y) (fun j => (p j).R) i
  have hd : dist (p v.1).y (p w.1).y ≤ diameterAt p := by
    rw [dist_eq_norm]
    exact (Collision.norm_le_radius _).trans (Network.Volume.distance_le
      (fun j => (p j).y) (fun j => (p j).R) v.1 w.1)
  have hy' := near_base ht hy
  rw [dist_comm y] at hy'
  linarith only [near_base ht hx,hy',hd,hr v.1,hr w.1,
    dist_triangle x (p v.1).y y,dist_triangle (p v.1).y (p w.1).y y]

theorem depth_bound (C : Chart m n H t p d) (hm : 0 < m) (hH : 100 ≤ H) (ht : 100 ≤ t)
    (i : Position d) : C.depth i ≤ C.top := by
  by_contra! hn
  have hr : (p i.1).R ≤ diameterAt p :=
    Network.Volume.size_le (fun j => (p j).y) (fun j => (p j).R) i.1
  have hg := Cost.increasing C.positive (Cost.ratio hm C.positive C.step)
  linarith only [C.positive C.top,hg hn.le,C.ample hH i,outer_size ht p i,hr,C.low]

theorem together (hm : 0 < m) (hH : 100 ≤ H) (ht : 100 ≤ t) :
    Cluster L 0 0 (support h) (C.apex i₀) := by
  apply cluster (spacing m n i₀)
  · intro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact Nat.succ_le_succ (Nat.add_le_add_left (C.depth_bound hm hH ht v.1) i₀)
  intro x hx y hy
  obtain ⟨v,_,rfl⟩ := mem_image.mp hx
  obtain ⟨w,_,rfl⟩ := mem_image.mp hy
  rw [C.apex_scale]
  have h₀ : 0 ≤ diameterAt p := Network.Volume.diameter_nonneg _ _
  exact (distance_bound ht (center_band h hH ht v) (center_band h hH ht w)).trans
    (by linarith only [C.low,h₀])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart
end
