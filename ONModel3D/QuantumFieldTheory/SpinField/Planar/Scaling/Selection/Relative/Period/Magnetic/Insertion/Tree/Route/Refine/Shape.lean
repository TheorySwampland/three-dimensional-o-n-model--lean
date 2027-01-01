module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Refine.Parent

/-! Shrinking magnetic legs preserves the containment order on a legal collection. Only the action on the existing nodes is required. -/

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

open Network.Flow.Room (yield_center yield_hole yield_last yield_free apart_excludes within_excludes)
open Network.Flow.Mark.Tree (injective)

structure Relabel (A B : ℝ) (s : Finset Item) (f : Item → Item) : Prop where
  inj : Set.InjOn f ↑s
  nested_iff : ∀ i ∈ s, ∀ j ∈ s, Within A B (f i) (f j) ↔ Within A B i j

variable {d : Spacing} {g : Sphere}

theorem yield_within (h : Ratio A B) (hd : d.val ≤ 1) (hi : Within A B i j) :
    Within A B (Network.Flow.yield A d g i) (Network.Flow.yield A d g j) := by
  rw [Within,yield_center,yield_center,yield_hole]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (yield_last hd _ _ _ _) h.pos.le)).trans_lt hi

theorem yield_apart (h : Ratio A B) (hd : d.val ≤ 1) (hi : Network.Flow.Apart A B i j) :
    Network.Flow.Apart A B (Network.Flow.yield A d g i) (Network.Flow.yield A d g j) := by
  rw [Network.Flow.Apart,yield_center,yield_center]
  exact (add_le_add (mul_le_mul_of_nonneg_left (yield_last hd _ _ _ _) h.pos.le)
    (mul_le_mul_of_nonneg_left (yield_last hd _ _ _ _) h.pos.le)).trans_lt hi

theorem relabel (h : Ratio A B) (hw : Legal A B w.2) (hd : d.val ≤ 1) (g : Sphere) :
    Relabel A B (nodes w) (Network.Flow.yield A d g) := by
  let v := Network.Flow.each (Network.Flow.yield A d) g w
  have hv : Legal A B v.2 := fun _ _ hn => yield_free h.pos.le hd g (hw hn)
  constructor
  · intro i hi j hj he
    obtain ⟨a,rfl⟩ := mem_nodes.mp hi
    obtain ⟨b,rfl⟩ := mem_nodes.mp hj
    exact congrArg w.2 (injective h.one h.large.le hv (show v.2 a = v.2 b from he))
  intro i hi j hj
  refine ⟨fun ht => ?_,yield_within h hd⟩
  by_cases he : i = j
  · subst j
    exact False.elim (within_excludes h ht ht)
  rcases (legal_set h hw).pair i hi j hj he with hu|hu|hu
  · exact False.elim (apart_excludes h (yield_apart h hd hu) ht)
  · exact hu
  exact False.elim (within_excludes h (yield_within h hd hu) ht)

variable {f : Item → Item}

theorem Relabel.parent (h : Relabel A B s f) (hp : Old s p) (hi : i ∈ s) :
    parent A B (s.image f) (p.map f) (f i) ↔ parent A B s p i := by
  cases p with
  | none =>
    constructor
    · exact fun ht j hj hij => ht _ (mem_image_of_mem f hj) ((h.nested_iff i hi j hj).mpr hij)
    intro ht y hy hyi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact ht j hj ((h.nested_iff i hi j hj).mp hyi)
  | some j =>
    have hj := hp j rfl
    constructor
    · intro ht
      exact ⟨hj,(h.nested_iff i hi j hj).mp ht.2.1,fun k hk hik hkj =>
        ht.2.2 _ (mem_image_of_mem f hk) ((h.nested_iff i hi k hk).mpr hik)
          ((h.nested_iff k hk j hj).mpr hkj)⟩
    intro ht
    refine ⟨mem_image_of_mem f hj,(h.nested_iff i hi j hj).mpr ht.2.1,?_⟩
    intro y hy hyi hyj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    exact ht.2.2 k hk ((h.nested_iff i hi k hk).mp hyi) ((h.nested_iff k hk j hj).mp hyj)

theorem Relabel.children (h : Relabel A B s f) (hp : Old s p) :
    children A B (s.image f) (p.map f) = (children A B s p).image f := by
  ext y
  rw [mem_children,mem_image,mem_image]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,ht⟩
    exact ⟨i,mem_children.mpr ⟨hi,(h.parent hp hi).mp ht⟩,rfl⟩
  rintro ⟨i,hi,rfl⟩
  obtain ⟨hi,ht⟩ := mem_children.mp hi
  exact ⟨⟨i,hi,rfl⟩,(h.parent hp hi).mpr ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Refine
end
