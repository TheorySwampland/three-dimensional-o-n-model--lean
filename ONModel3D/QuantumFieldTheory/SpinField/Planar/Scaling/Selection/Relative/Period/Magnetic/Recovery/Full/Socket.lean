module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Outside
import Mathlib.Tactic.Linarith

/-! Remove one slot and put the remaining slots and exterior back
into its affine frame. The exterior then tests the removed slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open Network Network.Flow Finset
open Mark.Tree (nodes nodes_join mem_nodes)
open Mark (undo)
open Slot (Local)
open Initial.Place (stack_mem act omitAt restore Clear Valid)
open Placement (Layout place)
open scoped Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q : ℝ} {k : ℕ}
    (L : Layout F q u k) (x : Fin k → Local F q) (i : Fin k) (O : Family)

def frame : Sphere := (L.center i,L.scale i)
def others := join O (L.assemble (omitAt x i)).val
def socket := place (undo (frame L i)).1 (undo (frame L i)).2 (others L x i O)

theorem mem_others (a : Item) :
    a ∈ nodes (others L x i O) ↔
      a ∈ nodes O ∨ ∃ j, j ≠ i ∧ a ∈ nodes (L.families x j) := by
  rw [others,nodes_join,mem_union,Layout.assemble,stack_mem]
  refine or_congr_right (exists_congr fun j => ?_)
  by_cases hj : j = i
  · subst j
    rw [Layout.families,omitAt,Function.update_self,mem_nodes]
    exact ⟨fun ⟨t,_⟩ => Fin.elim0 t,fun h => (h.1 rfl).elim⟩
  simp only [Layout.families,omitAt,Function.update_of_ne hj,hj,ne_eq,not_false_eq_true,true_and]

theorem socket_nodes (w : Local F q) :
    (nodes (join (socket L x i O) w.val)).image (act (frame L i)) =
      nodes (join O (L.assemble (Function.update x i w)).val) := by
  rw [nodes_join,image_union,socket,restore,nodes_join,Layout.assemble]
  ext a
  rw [mem_union,mem_others,← Initial.Place.nodes (frame L i),mem_union,stack_mem]
  constructor
  · rintro ((h|⟨j,hj,he⟩)|h)
    · exact Or.inl h
    · exact Or.inr ⟨j,by simpa only [Layout.families,Function.update_of_ne hj] using he⟩
    exact Or.inr ⟨i,by rw [Layout.families,Function.update_self]; exact h⟩
  rintro (h|⟨j,hj⟩)
  · exact Or.inl (Or.inl h)
  by_cases he : j = i
  · subst j
    rw [Layout.families,Function.update_self] at hj
    exact Or.inr hj
  exact Or.inl (Or.inr ⟨j,he,by simpa only [Layout.families,Function.update_of_ne he] using hj⟩)

theorem apart {a : Item} {j : Fin k} (ha : a ∈ nodes (L.families x j)) {r : ℝ}
    (hs : r + (L.scale j).val * q ≤ ‖L.center i - L.center j‖) :
    r + F.protect * a.last F.ratio.val < ‖a.center - L.center i‖ := by
  obtain ⟨l,hl⟩ := mem_nodes.mp ha
  have ht := Placement.inside_place (x j).property (L.center j) (L.scale j) l
  change ‖((L.families x j).2 l).center - L.center j‖ +
    F.protect * ((L.families x j).2 l).last F.ratio.val < _ at ht
  rw [hl] at ht
  have hb := norm_sub_le (L.center i-a.center) (L.center j-a.center)
  rw [sub_sub_sub_cancel_right,norm_sub_rev (L.center i) a.center,norm_sub_rev (L.center j) a.center] at hb
  linarith only [ht,hb,hs]

variable {O} (hA : 1 ≤ F.protect) (hO : Exterior F u O)

include hA hO

theorem socket_exterior : Exterior F q (socket L x i O) := by
  have hv : Valid F (others L x i O) := hO.join hA _
  obtain ⟨m,hm⟩ := L.period i
  have ht : (undo (frame L i)).2.val = F.period^(-m) := by rw [zpow_neg,← hm]; rfl
  refine ⟨⟨Placement.legal_place _ _ hv.1,Placement.tuned_place _ _ ht hv.2⟩,fun j => ?_⟩
  let a := (others L x i O).2 j
  change Outside F q (act (undo (frame L i)) a)
  rcases (mem_others L x i O a).mp (mem_nodes.mpr ⟨j,rfl⟩) with h|⟨l,hl,h⟩
  · obtain ⟨t,he⟩ := mem_nodes.mp h
    rw [← he]
    exact (hO.outside t).move (L.inside i)
  exact apart_move (apart L x i h (L.apart i l hl.symm)).le

structure Open (L : Layout F q u k) (i : Fin k) : Prop where
  inside : ‖L.center i‖ + (L.scale i).val < u
  apart : ∀ j, i ≠ j → (L.scale i).val + (L.scale j).val*q ≤ ‖L.center i-L.center j‖

theorem socket_remote (hc : Open L i) : Mark.Book.Remote F (socket L x i O) := by
  have hv : Valid F (others L x i O) := hO.join hA _
  obtain ⟨m,hm⟩ := L.period i
  refine Initial.Place.remote hv (q := frame L i) hm (fun j => ?_)
  have ha := (mem_others L x i O _).mp (mem_nodes.mpr ⟨j,rfl⟩)
  rcases ha with h|⟨l,hl,h⟩
  · obtain ⟨t,he⟩ := mem_nodes.mp h
    rw [← he]
    exact (hO.outside t).clear hc.inside
  exact Or.inl ((apart L x i h (hc.apart l hl.symm)).trans_le (Current.Multiple.norm_le_radius _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
