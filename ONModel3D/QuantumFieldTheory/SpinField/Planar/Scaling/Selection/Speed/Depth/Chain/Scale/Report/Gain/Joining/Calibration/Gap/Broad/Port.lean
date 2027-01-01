module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Align
import Mathlib.Tactic.Linarith

/-! Remove one slot and put the remaining slots and exterior back
into its affine frame. The exterior then tests the removed slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Layout

open Network Network.Flow Finset
open Letter.Period.Magnetic
open Mark.Tree (nodes nodes_join mem_nodes)
open Mark (undo)
open Slot (Local)
open Initial.Place (stack_mem act omitAt restore Clear Valid)
open Placement (place)
open Symmetry.Cube (Cover)
open scoped Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q : ℝ} {k : ℕ}
    (L : Layout F u k) (x : Fin k → Local F u) (i : Fin k) (O : Family)

def frame : Sphere := (L.center i,L.scale i)
def others := join O (L.assemble (omitAt x i)).val
def socket := place (undo (frame L i)).1 (undo (frame L i)).2 (others L x i O)

def fits := ∀ j, j ≠ i → Slot.ValidLocal F (L.room j) (x j).val

theorem allowed_slot (hi : L.room i = u) (w : Local F u) :
    L.allowed (Function.update x i w) ↔ L.fits x i := by
  constructor
  · intro hx j hj
    simpa only [Function.update_of_ne hj] using hx j
  intro hx j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self,hi]
    exact w.property
  rw [Function.update_of_ne hj]
  exact hx j hj

variable (hi : L.room i = u) (hx : L.fits x i)
include hi hx

theorem mem_others (a : Item) :
    a ∈ nodes (others L x i O) ↔
      a ∈ nodes O ∨ ∃ j, j ≠ i ∧ a ∈ nodes (L.pieces x j) := by
  rw [others,nodes_join,mem_union,omitAt,L.assembled _ ((L.allowed_slot x i hi _).mpr hx),stack_mem]
  refine or_congr_right (exists_congr fun j => ?_)
  by_cases hj : j = i
  · subst j
    rw [pieces,Function.update_self,mem_nodes]
    exact ⟨fun ⟨t,_⟩ => Fin.elim0 t,fun h => (h.1 rfl).elim⟩
  simp only [pieces,Function.update_of_ne hj,hj,ne_eq,not_false_eq_true,true_and]

theorem socket_nodes (w : Local F u) :
    (nodes (join (socket L x i O) w.val)).image (act (frame L i)) =
      nodes (join O (L.assemble (Function.update x i w)).val) := by
  rw [nodes_join,image_union,socket,restore,nodes_join,L.assembled _ ((L.allowed_slot x i hi _).mpr hx)]
  ext a
  rw [mem_union,mem_others L x i O hi hx,← Initial.Place.nodes (frame L i),mem_union,stack_mem]
  constructor
  · rintro ((h|⟨j,hj,he⟩)|h)
    · exact Or.inl h
    · exact Or.inr ⟨j,by simpa only [pieces,Function.update_of_ne hj] using he⟩
    exact Or.inr ⟨i,by rw [pieces,Function.update_self]; exact h⟩
  rintro (h|⟨j,hj⟩)
  · exact Or.inl (Or.inl h)
  by_cases he : j = i
  · subst j
    rw [pieces,Function.update_self] at hj
    exact Or.inr hj
  exact Or.inl (Or.inr ⟨j,he,by simpa only [pieces,Function.update_of_ne he] using hj⟩)

omit hi hx in
theorem separated {a : Item} {j : Fin k} (hv : Slot.ValidLocal F (L.room j) (x j).val) (ha : a ∈ nodes (L.pieces x j)) {r : ℝ}
    (hs : r + (L.scale j).val * L.room j ≤ ‖L.center i - L.center j‖) :
    r + F.protect * a.last F.ratio.val < ‖a.center - L.center i‖ := by
  obtain ⟨l,hl⟩ := mem_nodes.mp ha
  have ht := Placement.inside_place hv (L.center j) (L.scale j) l
  change ‖((L.pieces x j).2 l).center - L.center j‖ +
    F.protect * ((L.pieces x j).2 l).last F.ratio.val < _ at ht
  rw [hl] at ht
  have hb := norm_sub_le (L.center i-a.center) (L.center j-a.center)
  rw [sub_sub_sub_cancel_right,norm_sub_rev (L.center i) a.center,norm_sub_rev (L.center j) a.center] at hb
  linarith only [ht,hb,hs]

omit hi hx

structure Open (L : Layout F u k) (i : Fin k) : Prop where
  ordinary : L.room i = u
  inside : ‖L.center i‖ + (L.scale i).val < u
  apart : ∀ j, i ≠ j → (L.scale i).val + (L.scale j).val*L.room j ≤ ‖L.center i-L.center j‖

variable {O} (hA : 1 ≤ F.protect) (hO : Symmetry.Cube.Cover F u O)
include hA hO hx

theorem socket_remote (hc : Open L i) : Mark.Book.Remote F (socket L x i O) := by
  have hv : Valid F (others L x i O) := hO.join hA _
  obtain ⟨m,hm⟩ := L.period i
  refine Initial.Place.remote hv (q := frame L i) hm (fun j => ?_)
  have ha := (mem_others L x i O hc.ordinary hx _).mp (mem_nodes.mpr ⟨j,rfl⟩)
  rcases ha with h|⟨l,hl,h⟩
  · obtain ⟨t,he⟩ := mem_nodes.mp h
    rw [← he]
    exact (hO.away t).clear hc.inside
  exact Or.inl ((separated L x i (hx l hl) h (hc.apart l hl.symm)).trans_le (Current.Multiple.norm_le_radius _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Layout
end
