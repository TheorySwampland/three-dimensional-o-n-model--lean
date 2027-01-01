module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Physical

/-! Place two mutually separated families of cells in one common region, with their actual radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board

open Network Network.Flow Finset Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open Exterior (Reading Separation)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v w r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y Z : Finset Site} {O : Family}

set_option maxHeartbeats 900000

structure RoomFor (r u v w : ℝ) (X Y Z : Finset Site) : Prop where
  fst : X ⊆ Z
  snd : Y ⊆ Z
  left : u ≤ w
  right : v ≤ w
  gap : ∀ x ∈ X, ∀ y ∈ Y, u+v ≤ ‖r • embed x - r • embed y‖

theorem smaller (hO : Separation F w r Z O) (hX : X ⊆ Z) (hu : u ≤ w) :
    Separation F u r X O := by
  refine ⟨hO.valid,fun x hx i => ?_⟩
  rcases hO.away x (hX hx) i with (ha|ha)|ha
  · exact .inl (.inl ((add_le_add_left hu _).trans ha))
  · exact .inl (.inr (by linarith only [ha,hu]))
  exact .inr (by linarith only [ha,hu])

namespace RoomFor

variable (h : RoomFor r u v w X Y Z)
include h

theorem swap : RoomFor r v u w Y X Z :=
  ⟨h.snd,h.fst,h.right,h.left,fun y hy x hx => by
    rw [add_comm,norm_sub_rev]; exact h.gap x hx y hy⟩

theorem exterior (b : Fiber F v r Y) (x : Site) (hx : x ∈ X) (i : Fin b.val.1) :
    Away F u (Placement.shift (-(r • embed x)) (b.val.2 i)) := by
  obtain ⟨y,hy,he⟩ := b.property.2.2 i
  have ht := dist_triangle (r • embed x) (b.val.2 i).center (r • embed y)
  rw [dist_comm (r • embed x) (b.val.2 i).center] at ht
  simp only [dist_eq_norm] at ht
  left
  left
  rw [center_shift,last_shift,← sub_eq_add_neg]
  linarith only [he,ht,h.gap x hx y hy]

theorem outside (hA : 1 ≤ F.protect) (hO : Separation F w r Z O) (b : Fiber F v r Y) :
    Separation F u r X (Flow.join O b.val) := by
  refine ⟨(smaller hO h.snd h.right).join hA b,fun x hx i => ?_⟩
  have he : (Flow.join O b.val).2 i ∈ nodes (Flow.join O b.val) := mem_nodes.mpr ⟨i,rfl⟩
  rw [nodes_join] at he
  rcases mem_union.mp he with he|he
  · obtain ⟨j,hj⟩ := mem_nodes.mp he
    rw [← hj]
    exact (smaller hO h.fst h.left).away x hx j
  obtain ⟨j,hj⟩ := mem_nodes.mp he
  rw [← hj]
  exact h.exterior b x hx j

theorem free (a : Fiber F u r X) (b : Fiber F v r Y) :
    FreePair F.protect F.ratio.val a.val b.val := by
  intro i j
  obtain ⟨x,hx,ha⟩ := a.property.2.2 i
  obtain ⟨y,hy,hb⟩ := b.property.2.2 j
  let c := (a.val.2 i).center
  let d := (b.val.2 j).center
  have ht := (dist_triangle (r • embed x) c (r • embed y)).trans
    (add_le_add_right (dist_triangle c d (r • embed y)) _)
  rw [dist_comm (r • embed x) c] at ht
  simp only [dist_eq_norm,c,d] at ht
  left
  unfold Apart
  exact lt_of_lt_of_le (by linarith only [ha,hb,ht,h.gap x hx y hy])
    (Current.Multiple.norm_le_radius _)

end RoomFor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
