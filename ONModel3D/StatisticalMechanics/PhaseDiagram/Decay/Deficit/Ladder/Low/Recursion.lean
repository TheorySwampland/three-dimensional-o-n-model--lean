module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Table
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Equation

/-! The exact recursion of the first, second and third cumulants of a posterior law under
one report, slow/triangle.md (2): the noise is the cumulant with the signal as an additional entry,
the drift is a sum of products of such cumulants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Finset Table.Partition Table.Partition.Series

variable {J : Type} [DecidableEq J]

theorem loga_empty (m : Series J ℝ) : loga m ∅ = 1 := by
  rw [loga, Fintype.sum_unique, parts_empty]
  have h1 : ∏ A ∈ (∅ : Finset (Finset J)), m A = 1 := prod_empty
  simp [h1]

/-- The logarithm of `1 + u` for a table without a constant, through the product rule. -/
theorem loga_insert {u : Series J ℝ} {a : J} {B : Finset J} (h : a ∉ B) (h0 : u ∅ = 0) : (slot a (loga u) * (1 + u)) B = slot a u B := by
  have h1 : expo (loga u) = 1 + u := by
    rw [expo_loga]
    ext C
    rw [unital, Series.add_apply, Series.one_apply]
    split_ifs with hC
    · rw [hC, h0, add_zero]
    · rw [zero_add]
  have h2 := expo_insert (loga u) h
  rw [h1, Series.add_apply, Series.one_apply, ite_eq_right (insert_nonempty a B).ne_empty,
    zero_add] at h2
  rw [← h2, slot_apply u h]

theorem loga_one {u : Series J ℝ} (h0 : u ∅ = 0) (a : J) : loga u {a} = u {a} := by
  have h := loga_insert (u := u) (a := a) (B := ∅) (notMem_empty a) h0
  rw [Series.mul_empty, slot_apply _ (notMem_empty a), slot_apply _ (notMem_empty a),
    Series.add_apply, h0, Series.one_apply, ite_eq_left rfl, add_zero, mul_one] at h
  simpa using h

theorem loga_two {u : Series J ℝ} (h0 : u ∅ = 0) {a c : J} (h : a ≠ c) :
    loga u {a,c} = u {a,c} - u {a} * u {c} := by
  have hn : a ∉ ({c} : Finset J) := by simpa using h
  have h1 := loga_insert (u := u) hn h0
  have hp : ({c} : Finset J).powerset = {∅, {c}} := by
    ext S; simp [subset_singleton_iff]
  rw [Series.mul_apply, hp, sum_insert (by simp), sum_singleton, slot_apply _ hn,
    slot_apply _ (notMem_empty a), slot_apply _ hn] at h1
  simp only [sdiff_empty, sdiff_self, Series.add_apply, Series.one_apply] at h1
  have h2 := loga_one h0 a
  have h3 : ({a} : Finset J) = insert a ∅ := by simp
  rw [← h3, h2] at h1
  simp at h1
  rw [h0, add_zero, mul_one] at h1
  linarith

theorem loga_three {u : Series J ℝ} (h0 : u ∅ = 0) {a c d : J} (hac : a ≠ c) (had : a ≠ d)
    (hcd : c ≠ d) : loga u {a,c,d} = u {a,c,d} - (u {a} * u {c,d} + u {c} * u {a,d} +
      u {d} * u {a,c}) + 2 * (u {a} * u {c} * u {d}) := by
  have hn : a ∉ ({c,d} : Finset J) := by simp [hac, had]
  have h1 := loga_insert (u := u) hn h0
  have hc : c ∉ ({d} : Finset J) := by simpa using hcd
  have hp : ({c,d} : Finset J).powerset = {∅, {d}, {c}, {c,d}} := by
    ext S
    simp only [mem_powerset, mem_insert, mem_singleton, subset_iff]
    constructor
    · intro h
      by_cases h2 : c ∈ S <;> by_cases h3 : d ∈ S
      · right; right; right; ext x; constructor
        · intro hx; simpa using h hx
        · intro hx; rcases mem_insert.mp hx with rfl | hx
          · exact h2
          · rw [mem_singleton.mp hx]; exact h3
      · right; right; left; ext x; constructor
        · intro hx; rcases h hx with rfl | rfl
          · simp
          · exact absurd hx h3
        · intro hx; rw [mem_singleton.mp hx]; exact h2
      · right; left; ext x; constructor
        · intro hx; rcases h hx with rfl | rfl
          · exact absurd hx h2
          · simp
        · intro hx; rw [mem_singleton.mp hx]; exact h3
      · left; ext x; constructor
        · intro hx; rcases h hx with rfl | rfl
          · exact absurd hx h2
          · exact absurd hx h3
        · intro hx; exact absurd hx (notMem_empty x)
    · rintro (rfl | rfl | rfl | rfl) x hx <;> simp at hx ⊢ <;> tauto
  have hs1 : ({c,d} : Finset J) \ {d} = {c} := by
    ext x; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h2 | h2,h3⟩
      · exact h2
      · exact absurd h2 h3
    · rintro rfl; exact ⟨.inl rfl,hcd⟩
  have hs2 : ({c,d} : Finset J) \ {c} = {d} := by
    ext x; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h2 | h2,h3⟩
      · exact absurd h2 h3
      · exact h2
    · rintro rfl; exact ⟨.inr rfl,hcd.symm⟩
  have hne : ({c} : Finset J) ≠ {d} := fun h2 => hcd (singleton_injective h2)
  rw [Series.mul_apply, hp, sum_insert (by simp), sum_insert, sum_insert, sum_singleton,
    slot_apply _ (notMem_empty a), slot_apply _ (by simpa using had),
    slot_apply _ (by simpa using hac), slot_apply _ hn, slot_apply _ hn, hs1, hs2] at h1
  · simp only [sdiff_empty, sdiff_self, Series.add_apply, Series.one_apply] at h1
    have h3 : ({a} : Finset J) = insert a ∅ := by simp
    rw [← h3, loga_one h0 a, show insert a ({d} : Finset J) = {a,d} from rfl,
      show insert a ({c} : Finset J) = {a,c} from rfl, loga_two h0 had, loga_two h0 hac] at h1
    simp at h1
    rw [h0, add_zero, mul_one] at h1
    linarith
  · simp only [mem_singleton]
    intro h2
    have h3 : c ∈ ({c,d} : Finset J) := by simp
    have h4 : d ∈ ({c} : Finset J) := by rw [h2]; simp
    exact hcd (mem_singleton.mp h4).symm
  · simp only [mem_insert, mem_singleton, not_or]
    refine ⟨hne.symm, fun h2 => ?_⟩
    have h4 : c ∈ ({d} : Finset J) := by rw [h2]; simp
    exact hcd (mem_singleton.mp h4)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
