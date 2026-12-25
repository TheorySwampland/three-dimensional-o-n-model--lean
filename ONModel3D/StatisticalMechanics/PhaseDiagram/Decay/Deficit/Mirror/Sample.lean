module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Linked

/-! Independent choices at a set of labels. An assignment is padded with zeros off its domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset

variable {L V : Type} [DecidableEq L] [Fintype L] [Zero V]
  {S T : Finset L} {U : L → Finset V} {x y : L → V}

def sample (U : L → Finset V) (S : Finset L) : Finset (L → V) :=
  Fintype.piFinset fun i => if i ∈ S then U i else {0}

theorem mem_sample : x ∈ sample U S ↔ (∀ i ∈ S, x i ∈ U i) ∧ (∀ i ∉ S, x i = 0) := by
  rw [sample, Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨fun i hi => by simpa only [ite_eq_left hi] using h i,
      fun i hi => by simpa only [ite_eq_right hi, mem_singleton] using h i⟩
  · rintro ⟨h, h'⟩ i
    split
    · exact h i ‹_›
    · exact mem_singleton.2 (h' i ‹_›)

theorem sample_univ (U : L → Finset V) : sample U univ = Fintype.piFinset U := by
  simp [sample]

theorem sample_empty (U : L → Finset V) : sample U ∅ = {0} := by
  ext x
  simp [mem_sample, funext_iff]

/-- Paste independent assignments on the two parts, leaving the second one unchanged off
the first part. -/
def paste (S : Finset L) (x y : L → V) : L → V := fun i => if i ∈ S then x i else y i

theorem paste_mem (h : Disjoint S T) (hx : x ∈ sample U S) (hy : y ∈ sample U T) :
    paste S x y ∈ sample U (S ∪ T) := by
  rw [mem_sample] at hx hy ⊢
  constructor
  · intro i hi
    rcases mem_union.1 hi with hi | hi
    · rw [paste, ite_eq_left hi]
      exact hx.1 i hi
    · rw [paste, ite_eq_right (disjoint_right.1 h hi)]
      exact hy.1 i hi
  · intro i hi
    rw [mem_union, not_or] at hi
    rw [paste, ite_eq_right hi.1]
    exact hy.2 i hi.2

theorem paste_zero_mem (hx : x ∈ sample U S) (ht : T ⊆ S) : paste T x 0 ∈ sample U T := by
  rw [mem_sample] at hx ⊢
  exact ⟨fun i hi => by rw [paste, ite_eq_left hi]; exact hx.1 i (ht hi),
    fun i hi => by rw [paste, ite_eq_right hi]; rfl⟩

/-- A sum over a disjoint union of labels can be computed by two independent sums. -/
theorem sum_paste {K : Type*} [AddCommMonoid K] (h : Disjoint S T) (U : L → Finset V) (F : (L → V) → K) :
    ∑ z ∈ sample U (S ∪ T), F z = ∑ x ∈ sample U S, ∑ y ∈ sample U T, F (paste S x y) := by
  rw [← sum_product']
  symm
  refine sum_bij' (fun p _ => paste S p.1 p.2) (fun z _ => (paste S z 0, paste T z 0))
    (fun p hp => paste_mem h (mem_product.1 hp).1 (mem_product.1 hp).2)
    (fun z hz => mem_product.2 ⟨paste_zero_mem hz subset_union_left, paste_zero_mem hz subset_union_right⟩)
    ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hx, hy⟩ := mem_product.1 hxy
    dsimp only at hx hy
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · by_cases hi : i ∈ S
      · simp [paste, hi]
      · simp [paste, hi, (mem_sample.1 hx).2 i hi]
    · by_cases hi : i ∈ T
      · simp [paste, hi, disjoint_right.1 h hi]
      · simp [paste, hi, (mem_sample.1 hy).2 i hi]
  · intro z hz
    funext i
    by_cases hi : i ∈ S
    · simp [paste, hi]
    by_cases hj : i ∈ T
    · simp [paste, hi, hj]
    · simp [paste, hi, hj, (mem_sample.1 hz).2 i (by simp [hi, hj])]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end
