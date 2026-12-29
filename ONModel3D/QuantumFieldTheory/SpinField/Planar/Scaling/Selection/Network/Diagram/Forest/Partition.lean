module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Forest
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Root subtrees partition the subdiagram. At each branch the child
subtrees partition its strict descendants, so every branch is counted
once and recursion on the subtree cardinality decreases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Forest

variable {s : Shape} {A B : ℝ} {x : Data s} {D : Finset (Branch s)}

private theorem inside_of_ancestor (hA : 1 < A) (hB : A^2 < B) {i j k : Branch s}
    (hij : i = j ∨ BranchInside A B x i j) (hjk : BranchInside A B x j k) :
    BranchInside A B x i k := by
  rcases hij with rfl | hij
  · exact hjk
  · exact hij.trans hA hB hjk

theorem child_subtree_card_lt (hA : 1 < A) (hB : A^2 < B) {i j : Branch s}
    (hj : j ∈ children A B x D (some i)) :
    (subtree A B x D j).card < (subtree A B x D i).card := by
  have hij := child_inside hj
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨subtree_mono hA hB hij, fun he => ?_⟩
  have hiD : i ∈ D := (mem_children.mp hj).2.1
  have hi : i ∈ subtree A B x D j := he ▸ mem_subtree.mpr ⟨hiD, Or.inl rfl⟩
  rcases (mem_subtree.mp hi).2 with h | h
  · exact inside_ne hA hB hij h.symm
  · exact (inside_outer_lt hA hB h).not_ge (inside_outer_lt hA hB hij).le

theorem child_subtrees_disjoint (h : Valid A B x) (hA : 1 < A) (hB : A^2 < B)
    (p : Option (Branch s)) :
    Set.PairwiseDisjoint (children A B x D p : Set (Branch s)) (subtree A B x D) := by
  intro i hi j hj hij
  refine Finset.disjoint_left.mpr fun k hki hkj => ?_
  have hi' := (mem_subtree.mp hki).2
  have hj' := (mem_subtree.mp hkj).2
  rcases hi' with rfl | hki
  · exact hj'.elim hij (children_incomparable hi hj)
  rcases hj' with rfl | hkj
  · exact children_incomparable hj hi hki
  rcases containing_comparable h hA hB hki hkj with he | hi' | hj'
  · exact hij he
  · exact children_incomparable hi hj hi'
  · exact children_incomparable hj hi hj'

theorem roots_biUnion (hA : 1 < A) (hB : A^2 < B) (D : Finset (Branch s)) :
    (roots A B x D).biUnion (subtree A B x D) = D := by
  classical
  ext j
  constructor
  · intro hj
    obtain ⟨i, _, hji⟩ := Finset.mem_biUnion.mp hj
    exact (mem_subtree.mp hji).1
  · intro hj
    let P := D.filter fun i => j = i ∨ BranchInside A B x j i
    have hP : P.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, Or.inl rfl⟩⟩
    obtain ⟨i, hi, hmax⟩ := P.exists_max_image (outer A B x) hP
    obtain ⟨hiD, hji⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_biUnion.mpr ⟨i, mem_children.mpr ⟨hiD, ?_⟩, mem_subtree.mpr ⟨hj, hji⟩⟩
    intro k hk hik
    have hkP : k ∈ P :=
      Finset.mem_filter.mpr ⟨hk, Or.inr (inside_of_ancestor hA hB hji hik)⟩
    exact (inside_outer_lt hA hB hik).not_ge (hmax k hkP)

theorem children_biUnion (hA : 1 < A) (hB : A^2 < B) {i : Branch s} (hi : i ∈ D) :
    (children A B x D (some i)).biUnion (subtree A B x D) =
      (subtree A B x D i).erase i := by
  classical
  ext j
  constructor
  · intro hj
    obtain ⟨k, hk, hjk⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨hjD, hjk⟩ := mem_subtree.mp hjk
    have hji := inside_of_ancestor hA hB hjk (child_inside hk)
    exact Finset.mem_erase.mpr ⟨inside_ne hA hB hji, mem_subtree.mpr ⟨hjD, Or.inr hji⟩⟩
  · intro hj
    obtain ⟨hjne,hjSub⟩ := Finset.mem_erase.mp hj
    obtain ⟨hjD,hji⟩ := mem_subtree.mp hjSub
    have hji' := hji.resolve_left hjne
    let P := D.filter fun k => (j = k ∨ BranchInside A B x j k) ∧ BranchInside A B x k i
    have hP : P.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hjD, Or.inl rfl, hji'⟩⟩
    obtain ⟨k, hk, hmax⟩ := P.exists_max_image (outer A B x) hP
    obtain ⟨hkD, hjk, hki⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_biUnion.mpr ⟨k, mem_children.mpr ⟨hkD, hi, hki, ?_⟩,
      mem_subtree.mpr ⟨hjD, hjk⟩⟩
    intro l hl hkl hli
    have hlP : l ∈ P :=
      Finset.mem_filter.mpr ⟨hl, Or.inr (inside_of_ancestor hA hB hjk hkl), hli⟩
    exact (inside_outer_lt hA hB hkl).not_ge (hmax l hlP)

theorem sum_roots_subtree {M : Type*} [AddCommMonoid M]
    (h : Valid A B x) (hA : 1 < A) (hB : A^2 < B) (D : Finset (Branch s))
    (f : Branch s → M) :
    ∑ i ∈ roots A B x D, ∑ j ∈ subtree A B x D i, f j = ∑ j ∈ D, f j := by
  classical
  change (∑ i ∈ children A B x D none, ∑ j ∈ subtree A B x D i, f j) = _
  rw [← Finset.sum_biUnion (child_subtrees_disjoint h hA hB (D := D) none)]
  change (∑ j ∈ (roots A B x D).biUnion (subtree A B x D), f j) = _
  rw [roots_biUnion hA hB]

theorem sum_subtree {M : Type*} [AddCommMonoid M]
    (h : Valid A B x) (hA : 1 < A) (hB : A^2 < B) {i : Branch s} (hi : i ∈ D)
    (f : Branch s → M) :
    f i + (∑ k ∈ children A B x D (some i), ∑ j ∈ subtree A B x D k, f j) =
      ∑ j ∈ subtree A B x D i, f j := by
  classical
  rw [← Finset.sum_biUnion (child_subtrees_disjoint h hA hB (D := D) (some i)),
    children_biUnion hA hB hi, add_comm, Finset.sum_erase_add _ _ (mem_subtree.mpr ⟨hi, Or.inl rfl⟩)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Forest
end
