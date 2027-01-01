module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Separation

/-! Omit one occupied support and keep the exact other nodes in its exterior frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior

open Network Network.Flow Finset Acceleration Calibration
open Slot (Room Mass scale)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y : Finset Site} {O : Family}
open Function (update update_of_ne update_self)
open QFTInfra.Foundation (Point)
variable {n : ℕ} {P : Fin n → Finset Site}
    (L : Layout F u v r s P Y) (x : ∀ i, Fiber F u r (P i)) (i : Fin n)

def frame : Sphere := (L.center i,L.scale i)

def others (O : Family) :=
  Flow.join O (L.assemble (update x i (Support.unit F u r (P i)))).val

def socket (O : Family) :=
  let q := Mark.undo (frame L i)
  Placement.place q.1 q.2 (others L x i O)

theorem mem_others (a : Item) :
    a ∈ nodes (others L x i O) ↔ a ∈ nodes O ∨
      ∃ j, j ≠ i ∧ a ∈ (nodes (x j).val).image (act (frame L j)) := by
  rw [others,nodes_join,mem_union,Turn.assembled]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨j,hj⟩
    by_cases he : j = i
    · subst j
      rw [update_self] at hj
      obtain ⟨b,hb,_⟩ := mem_image.mp hj
      obtain ⟨z,_⟩ := mem_nodes.mp hb
      exact Fin.elim0 z
    rw [update_of_ne he] at hj
    exact ⟨j,he,hj⟩
  rintro ⟨j,hj,he⟩
  exact ⟨j,by rw [update_of_ne hj]; exact he⟩

theorem socket_nodes (O : Family) (w : Fiber F u r (P i)) :
    (nodes (Flow.join (socket L x i O) w.val)).image (act (frame L i)) =
      nodes (Flow.join O (L.assemble (update x i w)).val) := by
  rw [nodes_join,image_union,socket,Initial.Place.restore,nodes_join]
  ext a
  rw [mem_union,mem_others,mem_union,Turn.assembled]
  constructor
  · rintro ((ha|⟨j,hj,he⟩)|ha)
    · exact .inl ha
    · exact .inr ⟨j,by rw [update_of_ne hj]; exact he⟩
    exact .inr ⟨i,by rw [update_self]; exact ha⟩
  rintro (ha|⟨j,hj⟩)
  · exact .inl (.inl ha)
  by_cases he : j = i
  · subst j
    rw [update_self] at hj
    exact .inr hj
  rw [update_of_ne he] at hj
  exact .inl (.inr ⟨j,he,hj⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior
end
