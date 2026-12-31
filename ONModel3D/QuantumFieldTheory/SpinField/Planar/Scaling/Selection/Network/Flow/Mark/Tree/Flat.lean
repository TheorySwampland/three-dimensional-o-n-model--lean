module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Graft

/-! A family with no containment is just a product. At an outside opening the insertion multiplies the complete old reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree

open Finset
open QFTInfra.Foundation (radius)
open scoped Classical

variable {A B : ℝ} {s t : Finset Item} {i j k : Item}

variable {X : Type*} [CommMonoid X] (R : Item → X → X)

theorem flat (h : ∀ i ∈ s, ∀ j ∈ s, ¬Within A B i j) :
    Evaluates A B R s (∏ i ∈ s, R i 1) := by
  have hr : children A B s none = s := by
    ext i
    rw [mem_children]
    exact ⟨fun hi => hi.1,fun hi => ⟨hi,h i hi⟩⟩
  refine ⟨fun i => R i 1,?_,by rw [product,hr]⟩
  intro i hi
  have he : children A B s (some i) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun j hj => ?_
    exact h j (mem_children.mp hj).1 i hi (child_inside hj)
  rw [product,he,prod_empty]

theorem single (hA : 1 ≤ A) (hB : 1 ≤ B) (i : Item) :
    Evaluates A B R {i} (R i 1) := by
  have h : ∀ j ∈ ({i} : Finset Item), ∀ k ∈ ({i} : Finset Item), ¬Within A B j k := by
    intro j hj k hk
    rw [mem_singleton.mp hj,mem_singleton.mp hk]
    exact fun h => lt_irrefl _ (smaller hA hB h)
  simpa only [prod_singleton] using flat R h

variable {R} {C : Item → Prop} {x y : X}

theorem Evaluates.clear (h : Evaluates A B R s y) (hc : ∀ i ∈ s, ¬C i) (x : X) :
    Encloses A B s C R x (y*x) := by
  refine ⟨y,h.congr ?_,?_⟩
  · intro i hi z
    have hp : ¬position A B s C (some i) := fun e => hc i hi e.2.1
    rw [plug,insertAt,ite_eq_right hp,mul_one]
  rw [insertAt,ite_eq_left (show position A B s C none from hc)]

theorem encloses_single (hA : 1 ≤ A) (hB : 1 ≤ B) (hc : C i) (R : Item → X → X) (x : X) :
    Encloses A B {i} C R x (R i x) := by
  have hp : position A B {i} C (some i) := by
    refine ⟨mem_singleton_self _,hc,fun k hk _ => ?_⟩
    rw [mem_singleton.mp hk]
    exact fun h => lt_irrefl _ (smaller hA hB h)
  have hn : ¬position A B {i} C none := fun e => e i (mem_singleton_self _) hc
  refine ⟨_,single _ hA hB i,?_⟩
  rw [insertAt,ite_eq_right hn,mul_one,plug,insertAt,ite_eq_left hp,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree
end
