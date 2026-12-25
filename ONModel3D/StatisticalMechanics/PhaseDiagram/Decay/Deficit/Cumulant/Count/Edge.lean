module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.State
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Layer.Count

/-! The recorded edges are independent, lemma 5 of research/phase-diagram/work/deficit-merge.md.
For a partition of the labels the number of recorded edges inside the classes plus the excess of
the blocks over the classes which they meet never grows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count

open Finset

variable {ι Q : Type} [DecidableEq ι] [DecidableEq Q]

/-- The excess of a set over the number of the classes which it meets. -/
def excess (q : ι → Q) (C : Finset ι) : ℤ := (#C : ℤ) - #(C.image q)

omit [DecidableEq ι] in
theorem excess_nonneg (q : ι → Q) (C : Finset ι) : 0 ≤ excess q C := by
  have := card_image_le (s := C) (f := q)
  unfold excess; omega

theorem excess_union (q : ι → Q) {A B : Finset ι} (h : Disjoint A B) :
    excess q A + excess q B ≤ excess q (A ∪ B) := by
  have h1 := card_union_of_disjoint h
  have h2 := card_union_le (A.image q) (B.image q)
  rw [← image_union] at h2
  unfold excess; omega

theorem excess_mono (q : ι → Q) {A B : Finset ι} (h : A ⊆ B) : excess q A ≤ excess q B := by
  have h1 := excess_union q (disjoint_sdiff (s := A) (t := B))
  rw [union_sdiff_of_subset h] at h1
  have := excess_nonneg q (B \ A)
  omega

theorem excess_sum (q : ι → Q) {D : Finset (Finset ι)}
    (h : (D : Set (Finset ι)).PairwiseDisjoint id) : ∑ C ∈ D, excess q C ≤ excess q (D.biUnion id) := by
  induction D using Finset.induction_on with
  | empty => simp [excess]
  | insert A D hA ih =>
    rw [sum_insert hA, biUnion_insert]
    have h1 := ih (h.subset (by simp))
    have h2 : Disjoint A (D.biUnion id) := by
      rw [disjoint_biUnion_right]
      intro B hB
      exact h (by simp) (by simp [hB]) fun e => hA (e ▸ hB)
    have h3 := excess_union q h2
    simp only [id] at h1 h3 ⊢
    omega

/-- A label of a class which stays is removed. -/
theorem excess_erase (q : ι → Q) {C : Finset ι} {f g : ι} (hf : f ∈ C) (hg : g ∈ C) (h : f ≠ g)
    (e : q f = q g) : excess q (C.erase f) + 1 = excess q C := by
  have h1 : (C.erase f).image q = C.image q := by
    refine (image_subset_image (erase_subset _ _)).antisymm fun y hy => ?_
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
    rcases eq_or_ne k f with rfl | n
    · exact mem_image.2 ⟨g, mem_erase.2 ⟨h.symm, hg⟩, e.symm⟩
    · exact mem_image_of_mem q (mem_erase.2 ⟨n, hk⟩)
  have h2 := card_erase_add_one hf
  unfold excess; rw [h1]; omega

/-- Two disjoint parts which meet a common class. -/
theorem excess_split (q : ι → Q) {A B : Finset ι} (h : Disjoint A B) {f g : ι} (hf : f ∈ A)
    (hg : g ∈ B) (e : q f = q g) : excess q A + excess q B + 1 ≤ excess q (A ∪ B) := by
  have h1 := card_union_of_disjoint h
  have h2 := card_union_add_card_inter (A.image q) (B.image q)
  have h3 : 0 < #(A.image q ∩ B.image q) :=
    card_pos.2 ⟨q f, mem_inter.2 ⟨mem_image_of_mem q hf, e ▸ mem_image_of_mem q hg⟩⟩
  rw [← image_union] at h2
  unfold excess; omega

theorem sum_insert_le {A : Type} [DecidableEq A] {s : Finset A} {a : A} {f : A → ℤ} (h : 0 ≤ f a) :
    ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x := by
  by_cases k : a ∈ s
  · rw [insert_eq_self.2 k]; omega
  · rw [sum_insert k]

omit [DecidableEq Q] in
theorem split_disjoint {C U : Finset (Option ι)} {f g : ι} (h : f ≠ g)
    (hU : U ⊆ State.rest C f g) :
    Disjoint (insert (some f) U) (insert (some g) (State.rest C f g \ U)) := by
  rw [disjoint_left]
  intro k hk hk'
  rcases mem_insert.1 hk with rfl | hk <;> rcases mem_insert.1 hk' with hk' | hk'
  · exact h (Option.some.inj hk')
  · exact (mem_rest.1 (mem_sdiff.1 hk').1).2.1 rfl
  · subst hk'; exact (mem_rest.1 (hU hk)).1 rfl
  · exact (mem_sdiff.1 hk').2 hk

/-- The excess of all blocks. -/
def total (q : Option ι → Q) (s : State ι) : ℤ := ∑ C ∈ s.blocks, excess q C

/-- A step lowers the excess, by one when the two labels are in one class. -/
theorem total_step (q : Option ι → Q) {K : Frame ι} {j : ℕ} {s s' : State ι} (h : Step K j s s') :
    total q s' ≤ total q s ∧
      ((∀ f g, Near (K.near j) (K.point f) (K.point g) → q (some f) = q (some g)) →
        total q s' + 1 ≤ total q s) := by
  cases h with
  | @last C f g c e =>
    have h1 := sum_erase_add s.blocks (fun C => excess q C) c.mem
    have h2 := excess_nonneg q C
    refine ⟨by simp only [total, State.last]; omega, fun k => ?_⟩
    have h3 := excess_erase q c.left c.right (fun e => c.ne (Option.some.inj e)) (k f g c.near)
    have h4 := excess_nonneg q (C.erase (some f))
    simp only [total, State.last]; omega
  | @merge C f g c n =>
    have h1 := sum_erase_add s.blocks (fun C => excess q C) c.mem
    have h2 := sum_insert_le (s := s.blocks.erase C) (a := C.erase (some f))
      (f := fun C => excess q C) (excess_nonneg q _)
    have h3 := excess_mono q (erase_subset (some f) C)
    refine ⟨by simp only [total, State.merge]; omega, fun k => ?_⟩
    have h4 := excess_erase q c.left c.right (fun e => c.ne (Option.some.inj e)) (k f g c.near)
    simp only [total, State.merge]; omega
  | @split C f g U c hU =>
    obtain ⟨n, n', hU⟩ := mem_parts.1 hU
    set A := insert (some f) U
    set B := insert (some g) (State.rest C f g \ U)
    have h1 := sum_erase_add s.blocks (fun C => excess q C) c.mem
    have h2 := sum_insert_le (s := s.blocks.erase C) (a := B) (f := fun C => excess q C)
      (excess_nonneg q _)
    have h3 := sum_insert_le (s := insert B (s.blocks.erase C)) (a := A)
      (f := fun C => excess q C) (excess_nonneg q _)
    have hd : Disjoint A B := split_disjoint c.ne hU
    have hu : A ∪ B = C := by
      rw [insert_union, union_insert, union_sdiff_of_subset hU, insert_rest c.left c.right c.ne]
    have h4 := excess_union q hd
    rw [hu] at h4
    have h0 : total q (s.split j C f g U) = ∑ E ∈ insert A (insert B (s.blocks.erase C)), excess q E := rfl
    have h0' : total q s = ∑ E ∈ s.blocks, excess q E := rfl
    refine ⟨by omega, fun k => ?_⟩
    have h5 := excess_split q hd (mem_insert_self _ _) (mem_insert_self _ _) (k f g c.near)
    rw [hu] at h5
    omega

theorem record_sum (e : ℕ → ℕ) (j : ℕ) (A : Finset ℕ) :
    ∑ i ∈ A, record e j i = ∑ i ∈ A, e i + if j ∈ A then 1 else 0 := by
  have h (i : ℕ) : record e j i = e i + if i = j then 1 else 0 := by
    by_cases k : i = j
    · subst k; simp [record]
    · simp [record, k]
  simp only [h, sum_add_distrib, sum_ite_eq']

theorem Step.edge {K : Frame ι} {j : ℕ} {s s' : State ι} (h : Step K j s s') :
    s'.edge = record s.edge j := by cases h <;> rfl

/-- The edges of the layers `A` pay with the excess when their labels are in common classes. -/
theorem total_reach (q : Option ι → Q) {K : Frame ι} {j₀ J t : ℕ} {s₀ s : State ι}
    (h : Reach K j₀ J s₀ t s) (A : Finset ℕ)
    (hA : ∀ j ∈ A, ∀ f g, Near (K.near j) (K.point f) (K.point g) → q (some f) = q (some g)) :
    total q s + ∑ j ∈ A, (s.edge j : ℤ) ≤ total q s₀ + ∑ j ∈ A, (s₀.edge j : ℤ) := by
  induction h with
  | start => exact le_rfl
  | @step t s s' _ _ k ih =>
    have h1 := total_step q k
    have h2 := record_sum s.edge (t+1) A
    rw [← Step.edge k] at h2
    have h3 : (∑ j ∈ A, (s'.edge j : ℤ)) = ∑ j ∈ A, (s.edge j : ℤ) + if t+1 ∈ A then 1 else 0 := by
      exact_mod_cast h2
    by_cases m : t+1 ∈ A
    · have := h1.2 (hA _ m)
      simp only [m, ite_true] at h3
      omega
    · simp only [m, ite_false] at h3
      omega
  | next _ _ _ ih => exact ih

variable [Fintype ι]

/-- The coordinates of the labels as a position of the tables. -/
def position (x : ι → Site) : ι × Fin 3 → ℤ := fun p => x p.1 p.2

/-- Lemma 5: the recorded edges of length at most `w` are at most the contractions at `w`. -/
theorem edge_le {K : Frame ι} {D : Finset (Finset (Option ι))} (hD : Family D) {J t : ℕ}
    {s : State ι} (h : Reach K 0 J (initial D) t s) {w : ℝ} (A : Finset ℕ)
    (hA : ∀ j ∈ A, K.near j ≤ w) :
    ∑ j ∈ A, s.edge j ≤ Table.Layer.contraction Set.univ (position K.point) w := by
  classical
  let q : Option ι → Option (Table.Layer.Cluster Set.univ (position K.point) w) :=
    Option.map (Table.Layer.cluster Set.univ (position K.point) w)
  have h1 := total_reach q h A fun j hj f g k => by
    refine congrArg some (Quot.sound ⟨trivial, trivial, fun a => ?_⟩)
    have := (k a).trans (hA j hj)
    push_cast at this
    exact this
  have h2 : (0:ℤ) ≤ total q s := sum_nonneg fun C _ => excess_nonneg q C
  have h3 : total q (initial D) ≤ excess q univ :=
    (excess_sum q hD.disjoint).trans (excess_mono q (subset_univ _))
  have h4 : #(univ.image q) = Fintype.card (Table.Layer.Cluster Set.univ (position K.point) w) + 1 := by
    have hs : Function.Surjective q := by
      rintro (_ | c)
      · exact ⟨none, rfl⟩
      · obtain ⟨i, rfl⟩ := Table.Layer.cluster_surjective Set.univ (position K.point) w c
        exact ⟨some i, rfl⟩
    rw [image_univ_of_surjective hs, card_univ, Fintype.card_option]
  have h5 := Table.Layer.contraction_add Set.univ (position K.point) w
  have h6 : (∑ j ∈ A, ((initial D).edge j : ℤ)) = 0 := by simp [initial]
  have h7 : excess q univ = (Fintype.card ι + 1 : ℤ) - #(univ.image q) := by
    rw [excess, card_univ, Fintype.card_option]; push_cast; ring
  have h8 : (∑ j ∈ A, (s.edge j : ℤ)) = ((∑ j ∈ A, s.edge j : ℕ) : ℤ) := by push_cast; rfl
  omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count
end
