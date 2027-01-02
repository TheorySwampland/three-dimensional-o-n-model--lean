module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Antichain
import Mathlib.Tactic.Linarith

/-! All leaves inspected below an annular observation are confined to a fixed finite box independent of the growing volume. -/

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

open TreeLaw (live_iff first)
open Critical (mem_box_norm)

def baseBox (p : I → Spot) (d : I → ℕ) (t : ℝ) (s : Spacing) :=
  univ.sup fun i : Position d => ⌈(10*reach p d t i + ‖label p d i‖) / s.val⌉₊

theorem first_point (s : Spacing) (L : Layout m) (z : ↥L.leaf) :
    coordinate s L (.inr (TreeLaw.first L z)) = axis s.val z.val := by
  change axis (scale s m (0+1)) z.val = _
  rw [node_size,pow_zero,mul_one]

theorem first_inside {s : Spacing} {z : Site} {i : Position d}
    (hi : axis s.val z ∈ band p d t i) : z ∈ box (baseBox p d t s) := by
  have h₁ : ‖axis s.val z - label p d i‖ < 10*reach p d t i :=
    (Collision.norm_le_radius _).trans_lt hi.1
  have h₂ := norm_le_norm_sub_add (axis s.val z) (label p d i)
  have h₃ : ‖axis s.val z‖ = s.val * ‖z‖ := by
    simpa only [show axis s.val 0 = 0 from by ext; simp [axis],dist_zero_right]
      using axis_dist s.property z 0
  have h₄ : ‖z‖ ≤ (10*reach p d t i + ‖label p d i‖) / s.val :=
    (le_div_iff₀' s.property).mpr (by linarith only [h₁,h₂,h₃])
  exact mem_box_norm.mpr (h₄.trans ((Nat.le_ceil _).trans
    (Nat.cast_le.mpr (le_sup (f := fun i : Position d =>
      ⌈(10*reach p d t i + ‖label p d i‖) / s.val⌉₊) (mem_univ i)))))

theorem interior (hH : 100 ≤ H) (ht : 100 ≤ t) (hL : Regular L) :
    Stationary.Interior (support h) (baseBox p d t (spacing m n i₀)) := by
  intro z hz
  obtain ⟨x,hx,hy⟩ := (live_iff ..).mp hz
  obtain ⟨v,_,rfl⟩ := mem_image.mp hx
  have he := descendant_band h hH ht hL v hy
  rw [first_point] at he
  exact first_inside he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart
end
