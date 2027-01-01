module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Forest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Part

/-! In a containment forest the ancestors of the insertion point form a chain. Each parent on its path either receives the point directly or has exactly one child on the path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route

open Finset
open scoped Classical
open Network.Flow (Item Sphere Family Within Free Apart)
open Network.Flow.Mark.Tree (children mem_children child_inside product branch_induction
  position Old plug insertAt nested smaller)

variable {A B : ℝ} {s : Finset Item} {i j : Item} {C : Item → Prop} {p : Option Item}

structure Line (A B : ℝ) (s : Finset Item) (C : Item → Prop) : Prop where
  up : ∀ i ∈ s, ∀ j ∈ s, Within A B i j → C i → C j
  chain : ∀ i ∈ s, ∀ j ∈ s, C i → C j → i ≠ j → Within A B i j ∨ Within A B j i

theorem siblings (hi : i ∈ children A B s p) (hj : j ∈ children A B s p) :
    ¬ Within A B i j := by
  cases p with
  | none => exact (mem_children.mp hi).2 j (mem_children.mp hj).1
  | some a =>
    intro h
    exact (mem_children.mp hi).2.2.2 j (mem_children.mp hj).1 h (child_inside hj)

theorem Line.single (h : Line A B s C) (hi : i ∈ children A B s p)
    (hj : j ∈ children A B s p) (ci : C i) (hne : j ≠ i) : ¬C j := by
  intro cj
  exact (h.chain i (mem_children.mp hi).1 j (mem_children.mp hj).1 ci cj hne.symm).elim
    (siblings hi hj) (siblings hj hi)

theorem quiet_children (ht : position A B s C p) (hi : i ∈ children A B s p) : ¬C i := by
  cases p with
  | none => exact ht i (mem_children.mp hi).1
  | some a => exact fun ci => ht.2.2 i (mem_children.mp hi).1 ci (child_inside hi)

theorem Line.next (h : Line A B s C) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hp : Old s p) (hc : ∀ a, p = some a → C a) (hn : ¬ position A B s C p) :
    ∃ i ∈ children A B s p, C i := by
  let t := s.filter fun i => C i ∧ ∀ a, p = some a → Within A B i a
  have ht : t.Nonempty := by
    by_contra he
    apply hn
    cases p with
    | none =>
      intro i hi ci
      exact he ⟨i,mem_filter.mpr ⟨hi,ci,fun _ h => nomatch h⟩⟩
    | some a =>
      refine ⟨hp a rfl,hc a rfl,fun i hi ci hia => ?_⟩
      exact he ⟨i,mem_filter.mpr ⟨hi,ci,fun j hj => (Option.some.inj hj) ▸ hia⟩⟩
  obtain ⟨i,hi,hm⟩ := t.exists_max_image (fun j => A*j.last B) ht
  obtain ⟨hs,ci,hp'⟩ := mem_filter.mp hi
  refine ⟨i,mem_children.mpr ⟨hs,?_⟩,ci⟩
  have hu (j : Item) (hj : j ∈ s) (hij : Within A B i j)
      (ha : ∀ a, p = some a → Within A B j a) : False :=
    (smaller hA hB hij).not_ge (hm j (mem_filter.mpr ⟨hj,h.up i hs j hj hij ci,ha⟩))
  cases p with
  | none => exact fun j hj hij => hu j hj hij (fun _ h => nomatch h)
  | some a =>
    refine ⟨hp a rfl,hp' a rfl,fun j hj hij hja => hu j hj hij ?_⟩
    exact fun l he => (Option.some.inj he) ▸ hja

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route
end
