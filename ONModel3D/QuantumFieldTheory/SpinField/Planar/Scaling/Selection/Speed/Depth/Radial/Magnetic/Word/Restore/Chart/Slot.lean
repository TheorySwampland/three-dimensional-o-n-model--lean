module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Antichain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ancestor.Integer
import Mathlib.Tactic.Linarith

/-! The levels and the number of marks in a single physical annulus depend only on the local window parameters. -/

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

open Ancestor (names)

def capacity (m : ℕ) (H : ℝ) := (box (4 * ⌈H * width m⌉₊)).card

theorem shell_size (C : Chart m n H t p d) (i : Position d) :
    (shell (C.u i) (C.z i)).card ≤ capacity m H := by
  have hu : C.u i ≤ ⌈H * width m⌉₊ := by
    rw [C.round]
    exact Nat.ceil_mono ((div_le_iff₀ (C.positive _)).mpr (C.upper i))
  refine (card_le_card (sdiff_subset (t := Chain.Scale.Report.Gain.Trace.window (2*C.u i) (C.z i))
    (s := Chain.Scale.Report.Gain.Trace.window (4*C.u i) (C.z i)))).trans ?_
  rw [Chain.Scale.Report.Gain.Trace.window,StatisticalMechanics.move,card_map]
  exact card_le_card fun x hx => mem_box_norm.mpr ((mem_box_norm.mp hx).trans
    (Nat.cast_le.mpr (Nat.mul_le_mul_left 4 hu)))

theorem names_size {b N : ℕ} (hl : ∀ x ∈ A, L.level x = b) :
    (names L 0 (b+N) A).card ≤ A.card * (N+1) := by
  refine card_biUnion_le_card_mul _ _ _ (fun x hx => card_image_le.trans ?_)
  rw [hl x hx,Nat.card_Icc]
  omega

variable {hH : 100 ≤ H} {hw : Wide p} {ht : 100 ≤ t}

theorem one_position {i : Position d} {x : L.Index}
    (hx : x ∈ (layout h hH hw ht).only i) :
    L.level x = C.level i₀ i + 1 ∧
    dist (coordinate (spacing m n i₀) L x) (label p d i) ≤ 10*reach p d t i := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp hx
  refine ⟨rfl,?_⟩
  rw [dist_eq_norm]
  exact (Collision.norm_le_radius _).trans (center_band h hH ht ⟨i,v⟩).1.le

theorem one_card (hH : 100 ≤ H) (hw : Wide p) (ht : 100 ≤ t) (i : Position d) :
    ((layout h hH hw ht).only i).card ≤ capacity m H := by
  unfold Placement.Layout.only
  refine card_image_le.trans ?_
  rw [card_univ,Fintype.card_coe]
  exact C.shell_size i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart
end
