module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Touch
import Mathlib.Tactic.Linarith

/-! Every item of a legal graph has one parent, including the formal root above its maximal components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Refine

open Finset
open Network.Flow (Item Family Sphere Within Legal Free)
open Network.Flow.Mark.Tree (children mem_children child_inside product branch_induction
  position Old nodes mem_nodes parent nested smaller)
open Network.Flow.Room (Ratio)
open Critical (Spacing)
open scoped Classical

variable {A B : ℝ} {s : Finset Item} {i j : Item} {p : Option Item} {w : Family}

open Network.Flow.Mark.Tree (hole_bound)
open Network.Flow.Room (triangle)

structure LegalSet (A B : ℝ) (s : Finset Item) : Prop where
  ratio : Ratio A B
  pair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Free A B i j

theorem legal_set (h : Ratio A B) (hw : Legal A B w.2) : LegalSet A B (nodes w) := by
  refine ⟨h,fun i hi j hj hne => ?_⟩
  obtain ⟨a,rfl⟩ := mem_nodes.mp hi
  obtain ⟨b,rfl⟩ := mem_nodes.mp hj
  exact hw (fun e => hne (congrArg _ e))

def parents (s : Finset Item) : Finset (Option Item) := insert none (s.image some)

theorem parent_exists (h : Ratio A B) (s : Finset Item) (i : Item) :
    ∃ p ∈ parents s, parent A B s p i := by
  let t := s.filter (Within A B i)
  by_cases he : t.Nonempty
  · obtain ⟨j,hj,hm⟩ := t.exists_min_image (fun j => A*j.last B) he
    obtain ⟨hj,hij⟩ := mem_filter.mp hj
    refine ⟨some j,mem_insert_of_mem (mem_image_of_mem _ hj),hj,hij,fun k hk hik hkj => ?_⟩
    exact (smaller h.one h.large.le hkj).not_ge (hm k (mem_filter.mpr ⟨hk,hik⟩))
  exact ⟨none,mem_insert_self ..,fun j hj hij => he ⟨j,mem_filter.mpr ⟨hj,hij⟩⟩⟩

theorem parent_unique (h : LegalSet A B s) {q : Option Item}
    (hp : parent A B s p i) (hq : parent A B s q i) : p = q := by
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some j => exact False.elim (hp j hq.1 hq.2.1)
  | some j =>
    cases q with
    | none => exact False.elim (hq j hp.1 hp.2.1)
    | some k =>
      by_contra hn
      rcases h.pair j hp.1 k hq.1 (fun he => hn (congrArg _ he)) with ht|ht|ht
      · have h₁ := hp.2.1
        have h₂ := hq.2.1
        unfold Within at h₁ h₂
        unfold Network.Flow.Apart at ht
        have hA := h.ratio.one
        have hB := h.ratio.large.le
        linarith only [h₁,h₂,ht,triangle j.center i.center k.center,
          Network.Flow.radius_flip j.center i.center,hole_bound hA hB j,hole_bound hA hB k,
          mul_pos h.ratio.pos (i.last_pos hB)]
      · exact hq.2.2 j hp.1 hp.2.1 ht
      exact hp.2.2 k hq.1 hq.2.1 ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Refine
end
