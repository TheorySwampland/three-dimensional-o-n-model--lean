module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Exponential

/-! The partitions of the endpoints sorted by the connected components of the labels,
research/phase-diagram/work/deficit-mirror.md, L3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset
open Table.Partition Table.Partition.Series

variable {J L K : Type*} [DecidableEq J] [DecidableEq L] [CommRing K]

open scoped Classical in
/-- The partitions of a disjoint union without a part which meets both sides. -/
theorem sum_split {U V : Finset J} (h : Disjoint U V) (f g : Finset (Finset J) → K) :
    ∑ π : Finpartition (U ∪ V), (if ∀ A ∈ π.parts, A ⊆ U ∨ A ⊆ V then
      f (π.parts.filter (· ⊆ U)) * g (π.parts.filter (· ⊆ V)) else 0) =
        (∑ π : Finpartition U, f π.parts) * ∑ π : Finpartition V, g π.parts := by
  rw [sum_mul_sum, ← sum_product', ← sum_filter]
  have key {U V : Finset J} (h : Disjoint U V) (π : Finpartition (U ∪ V))
      (hπ : ∀ A ∈ π.parts, A ⊆ U ∨ A ⊆ V) : (π.parts.filter (· ⊆ U)).sup id = U := by
    ext i
    simp only [mem_sup, mem_filter, id]
    constructor
    · rintro ⟨A, ⟨-, hA⟩, hi⟩; exact hA hi
    · intro hi
      obtain ⟨A, hA, hiA⟩ := π.exists_mem (mem_union_left V hi)
      refine ⟨A, ⟨hA, (hπ A hA).resolve_right fun k => ?_⟩, hiA⟩
      exact disjoint_left.1 h hi (k hiA)
  have key' (π : Finpartition (U ∪ V)) (hπ : ∀ A ∈ π.parts, A ⊆ U ∨ A ⊆ V) :
      (π.parts.filter (· ⊆ V)).sup id = V := by
    have := key h.symm (π.copy (union_comm U V)) fun A hA => (hπ A hA).symm
    exact this
  have ne {U : Finset J} (π : Finpartition U) {A : Finset J} (hA : A ∈ π.parts) : A.Nonempty :=
    π.nonempty_of_mem_parts hA
  refine sum_bij' (fun π hπ => (π.ofSubset (filter_subset _ _) (key h π (mem_filter.1 hπ).2),
      π.ofSubset (filter_subset _ _) (key' π (mem_filter.1 hπ).2)))
    (fun p _ => ⟨p.1.parts ∪ p.2.parts, by
      rw [supIndep_iff_pairwiseDisjoint]
      intro A hA B hB hAB
      rcases mem_union.1 (mem_coe.1 hA) with hA | hA <;>
        rcases mem_union.1 (mem_coe.1 hB) with hB | hB
      · exact p.1.disjoint hA hB hAB
      · exact disjoint_of_subset_left (p.1.subset hA) (disjoint_of_subset_right (p.2.subset hB) h)
      · exact disjoint_of_subset_left (p.2.subset hA)
          (disjoint_of_subset_right (p.1.subset hB) h.symm)
      · exact p.2.disjoint hA hB hAB, by
      rw [sup_union, p.1.sup_parts, p.2.sup_parts], fun k => by
      rcases mem_union.1 k with k | k
      · exact p.1.bot_notMem k
      · exact p.2.bot_notMem k⟩) ?_ ?_ ?_ ?_ ?_
  · intro π _; simp
  · intro p _
    simp only [mem_filter, mem_univ, true_and, mem_union]
    rintro A (hA | hA)
    · exact Or.inl (p.1.subset hA)
    · exact Or.inr (p.2.subset hA)
  · intro π hπ
    refine Finpartition.ext ?_
    ext A
    simp only [Finpartition.ofSubset, mem_union, mem_filter]
    have := (mem_filter.1 hπ).2 A
    tauto
  · rintro ⟨p, q⟩ _
    refine Prod.ext (Finpartition.ext ?_) (Finpartition.ext ?_)
    · ext A
      simp only [Finpartition.ofSubset, mem_union, mem_filter]
      refine ⟨fun k => k.1.resolve_right fun hq => ?_, fun k => ⟨Or.inl k, p.subset k⟩⟩
      obtain ⟨i, hi⟩ := ne q hq
      exact disjoint_left.1 h (k.2 hi) (q.subset hq hi)
    · ext A
      simp only [Finpartition.ofSubset, mem_union, mem_filter]
      refine ⟨fun k => k.1.resolve_left fun hp => ?_, fun k => ⟨Or.inr k, q.subset k⟩⟩
      obtain ⟨i, hi⟩ := ne p hp
      exact disjoint_left.1 h (p.subset hp hi) (k.2 hi)
  · intro π _; rfl

variable [Fintype J]

/-- The elements with a label in `D`. -/
def over (g : J → L) (D : Finset L) : Finset J := univ.filter fun i => g i ∈ D

omit [DecidableEq J] in
theorem mem_over {g : J → L} {D : Finset L} {i : J} : i ∈ over g D ↔ g i ∈ D := by simp [over]

omit [DecidableEq J] in
theorem over_mono (g : J → L) {S D : Finset L} (h : S ⊆ D) : over g S ⊆ over g D := fun _ hi =>
  mem_over.2 (h (mem_over.1 hi))

/-- No part contains elements over `S` and over the rest of `D`. -/
def Closed (g : J → L) (D S : Finset L) (P : Finset (Finset J)) : Prop :=
  ∀ A ∈ P, A ⊆ over g S ∨ A ⊆ over g (D \ S)

/-- The labels in `D` are connected by the parts. -/
def Linked (g : J → L) (D : Finset L) (P : Finset (Finset J)) : Prop :=
  ∀ S ⊆ D, S.Nonempty → Closed g D S P → S = D

open scoped Classical in
/-- The labels connected to `a`. -/
def component (g : J → L) (D : Finset L) (a : L) (P : Finset (Finset J)) : Finset L :=
  D.filter fun l => ∀ S ⊆ D, a ∈ S → Closed g D S P → l ∈ S

variable {g : J → L} {D S : Finset L} {a : L} {P : Finset (Finset J)}

omit [DecidableEq J] in
theorem component_closed (hP : ∀ A ∈ P, A ⊆ over g D) : Closed g D (component g D a P) P := by
  classical
  intro A hA
  by_cases h : ∃ i ∈ A, g i ∈ component g D a P
  · obtain ⟨i, hi, hc⟩ := h
    refine Or.inl fun k hk => mem_over.2 (mem_filter.2 ⟨mem_over.1 (hP A hA hk), fun S hS ha hS' => ?_⟩)
    have hs := (mem_filter.1 hc).2 S hS ha hS'
    exact mem_over.1 (((hS' A hA).resolve_right fun h' =>
      (mem_sdiff.1 (mem_over.1 (h' hi))).2 hs) hk)
  · push Not at h
    exact Or.inr fun k hk => mem_over.2 (mem_sdiff.2 ⟨mem_over.1 (hP A hA hk), h k hk⟩)

open scoped Classical in
/-- The component of a label is the only connected closed set with it. -/
theorem component_eq (hP : ∀ A ∈ P, A ⊆ over g D) (hS : S ⊆ D) (ha : a ∈ S) :
    component g D a P = S ↔ Closed g D S P ∧ Linked g S (P.filter (· ⊆ over g S)) := by
  have hcS (h : Closed g D S P) : component g D a P ⊆ S := fun l hl =>
    (mem_filter.1 hl).2 S hS ha h
  have hac : a ∈ component g D a P := mem_filter.2 ⟨hS ha, fun _ _ h _ => h⟩
  constructor
  · rintro rfl
    refine ⟨component_closed hP, fun S' hS' hn hc => ?_⟩
    have hD : Closed g D S' P := fun A hA => by
      rcases component_closed (a := a) hP A hA with h | h
      · rcases hc A (mem_filter.2 ⟨hA, h⟩) with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (h1.trans (over_mono g (sdiff_subset_sdiff hS subset_rfl)))
      · exact Or.inr (h.trans (over_mono g (sdiff_subset_sdiff subset_rfl hS')))
    by_cases h : a ∈ S'
    · exact hS'.antisymm fun l hl => (mem_filter.1 hl).2 S' (hS'.trans hS) h hD
    · exfalso
      have h2 : Closed g D (D \ S') P := fun A hA => by
        rw [Finset.sdiff_sdiff_eq_self (hS'.trans hS)]; exact (hD A hA).symm
      obtain ⟨l, hl⟩ := hn
      exact (mem_sdiff.1 ((mem_filter.1 (hS' hl)).2 _ sdiff_subset
        (mem_sdiff.2 ⟨hS ha, h⟩) h2)).2 hl
  · rintro ⟨hc, hl⟩
    refine hl _ (hcS hc) ⟨a, hac⟩ fun A hA => ?_
    obtain ⟨hA, hAS⟩ := mem_filter.1 hA
    rcases component_closed (a := a) hP A hA with h | h
    · exact Or.inl h
    · exact Or.inr fun i hi => mem_over.2 (mem_sdiff.2 ⟨mem_over.1 (hAS hi),
        (mem_sdiff.1 (mem_over.1 (h hi))).2⟩)

open scoped Classical in
/-- The sum over the partitions which connect all labels. -/
def linked (g : J → L) (χ : Series J K) : Series L K := fun D =>
  ∑ π : Finpartition (over g D), if Linked g D π.parts then ∏ A ∈ π.parts, χ A else 0

/-- A function of sets of elements as a function of sets of labels. -/
def lift (g : J → L) (F : Series J K) : Series L K := fun D => F (over g D)

/-- The sum over all partitions of the elements is the sum over the partitions of the labels into
connected components. -/
theorem expo_over (g : J → L) (χ : Series J K) :
    lift g (expo χ) = expo (linked g χ) := by
  classical
  refine eq_expo ?_ fun a B h => ?_
  · have : over g ∅ = ∅ := by simp [over]
    rw [lift, this, expo_empty]
  rw [Series.mul_apply]
  change expo χ (over g (insert a B)) = _
  set D := insert a B
  have hsub (π : Finpartition (over g D)) : ∀ A ∈ π.parts, A ⊆ over g D := fun A hA => π.subset hA
  have hne (π : Finpartition (over g D)) : ∀ A ∈ π.parts, A.Nonempty := fun A hA =>
    π.nonempty_of_mem_parts hA
  have h1 (π : Finpartition (over g D)) : ∏ A ∈ π.parts, χ A = ∑ S ∈ B.powerset,
      if component g D a π.parts = insert a S then ∏ A ∈ π.parts, χ A else 0 := by
    have hac : a ∈ component g D a π.parts :=
      mem_filter.2 ⟨mem_insert_self a B, fun _ _ h _ => h⟩
    have hcD : component g D a π.parts ⊆ D := filter_subset _ _
    rw [sum_eq_single_of_mem ((component g D a π.parts).erase a) (mem_powerset.2 fun l hl =>
      (mem_insert.1 (hcD (mem_erase.1 hl).2)).resolve_left (mem_erase.1 hl).1) fun S hS hne => ?_]
    · rw [insert_erase hac, ite_eq_left rfl]
    · refine ite_eq_right fun e => hne ?_
      rw [e, erase_insert fun k => h (mem_powerset.1 hS k)]
  rw [expo, sum_congr rfl fun π _ => h1 π, sum_comm]
  refine sum_congr rfl fun S hS => ?_
  have haS : a ∉ S := fun k => h (mem_powerset.1 hS k)
  have hSD : insert a S ⊆ D := insert_subset_insert a (mem_powerset.1 hS)
  have hD : D \ insert a S = B \ S := by rw [insert_sdiff_insert, sdiff_insert_of_notMem h]
  rw [slot_apply _ haS]
  have hd : Disjoint (over g (insert a S)) (over g (B \ S)) := by
    rw [disjoint_left]
    intro i hi hi'
    rw [← hD] at hi'
    exact (mem_sdiff.1 (mem_over.1 hi')).2 (mem_over.1 hi)
  have hu : over g (insert a S) ∪ over g (B \ S) = over g D := by
    ext i
    rw [← hD, mem_union, mem_over, mem_over, mem_over, mem_sdiff]
    have := @hSD (g i)
    tauto
  have e := sum_split hd (fun P => if Linked g (insert a S) P then ∏ A ∈ P, χ A else 0)
    fun P => ∏ A ∈ P, χ A
  have t {U : Finset J} (hU : U = over g D) (F : Finset (Finset J) → K) :
      ∑ π : Finpartition (over g D), F π.parts = ∑ π : Finpartition U, F π.parts := by
    subst hU; rfl
  change _ = linked g χ (insert a S) * expo χ (over g (B \ S))
  rw [linked, expo, ← e, t hu fun P => if component g D a P = insert a S then ∏ A ∈ P, χ A else 0]
  refine sum_congr rfl fun π _ => ?_
  have hsub : ∀ A ∈ π.parts, A ⊆ over g D := fun A hA => by rw [← hu]; exact π.subset hA
  have hne : ∀ A ∈ π.parts, A.Nonempty := fun A hA => π.nonempty_of_mem_parts hA
  have hiff := component_eq (P := π.parts) hsub hSD (mem_insert_self a S)
  simp only [hiff, Closed, hD]
  by_cases hc : ∀ A ∈ π.parts, A ⊆ over g (insert a S) ∨ A ⊆ over g (B \ S)
  · rw [ite_eq_left hc]
    by_cases hl : Linked g (insert a S) (π.parts.filter (· ⊆ over g (insert a S)))
    · rw [ite_eq_left ⟨hc, hl⟩, ite_eq_left hl]
      refine Eq.trans (prod_congr ?_ fun _ _ => rfl) (prod_union ?_)
      · ext A
        simp only [mem_union, mem_filter]
        have := hc A
        tauto
      · rw [disjoint_left]
        intro A hA hA'
        obtain ⟨i, hi⟩ := hne A (mem_filter.1 hA).1
        exact disjoint_left.1 hd ((mem_filter.1 hA).2 hi) ((mem_filter.1 hA').2 hi)
    · rw [ite_eq_right fun k => hl k.2, ite_eq_right hl, zero_mul]
  · rw [ite_eq_right fun k => hc k.1, ite_eq_right hc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end
