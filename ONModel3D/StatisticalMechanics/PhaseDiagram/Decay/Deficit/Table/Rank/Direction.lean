module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank.Check
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

/-! The nine directions and the rank of a set of directions,
positive/rankgraph.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank

open Module

/-- The nine directions, three axes and six face diagonals. -/
def integer : Fin 9 → Fin 3 → ℤ :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![1,1,0], ![1,-1,0], ![1,0,1], ![1,0,-1], ![0,1,1], ![0,1,-1]]

/-- The nine directions as real vectors. -/
def direction (a : Fin 9) (c : Fin 3) : ℝ := integer a c

/-- The matrix with three given directions. -/
def minor (a b c : Fin 9) : Matrix (Fin 3) (Fin 3) ℤ := ![integer a, integer b, integer c]

/-- The triples of independent directions. -/
def triple : List (Fin 9 × Fin 9 × Fin 9) :=
  [(0,1,2), (0,1,5), (0,1,6), (0,1,7), (0,1,8), (0,2,3), (0,2,4), (0,2,7), (0,2,8), (0,3,5),
   (0,3,6), (0,3,7), (0,3,8), (0,4,5), (0,4,6), (0,4,7), (0,4,8), (0,5,7), (0,5,8), (0,6,7),
   (0,6,8), (0,7,8), (1,2,3), (1,2,4), (1,2,5), (1,2,6), (1,3,5), (1,3,6), (1,3,7), (1,3,8),
   (1,4,5), (1,4,6), (1,4,7), (1,4,8), (1,5,6), (1,5,7), (1,5,8), (1,6,7), (1,6,8), (2,3,4),
   (2,3,5), (2,3,6), (2,3,7), (2,3,8), (2,4,5), (2,4,6), (2,4,7), (2,4,8), (2,5,7), (2,5,8),
   (2,6,7), (2,6,8), (3,4,5), (3,4,6), (3,4,7), (3,4,8), (3,5,6), (3,5,7), (3,6,8), (3,7,8),
   (4,5,6), (4,5,8), (4,6,7), (4,7,8), (5,6,7), (5,6,8), (5,7,8), (6,7,8)]

theorem triple_det : ∀ t ∈ triple, (minor t.1 t.2.1 t.2.2).det ≠ 0 := by
  simp only [Matrix.det_fin_three]
  decide +kernel

theorem independent {a b c : Fin 9} (h : (minor a b c).det ≠ 0) :
    LinearIndependent ℝ ![direction a, direction b, direction c] := by
  have e : (Matrix.of ![direction a, direction b, direction c]) =
      (minor a b c).map (Int.castRingHom ℝ) := by
    ext i j
    fin_cases i <;> rfl
  apply Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of ![direction a, direction b, direction c])
  rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  simpa using h

theorem exists_third : ∀ a b : Fin 9, a ≠ b → ∃ c, (minor a b c).det ≠ 0 := by
  simp only [Matrix.det_fin_three]
  decide +kernel

theorem three_le {S : Set (Fin 9)} {a b c : Fin 9} (h : (minor a b c).det ≠ 0) (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) : 3 ≤ finrank ℝ (Submodule.span ℝ (direction '' S)) := by
  have := finrank_span_eq_card (independent h)
  rw [Fintype.card_fin] at this
  refine this.ge.trans (Submodule.finrank_mono (Submodule.span_mono ?_))
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩]

theorem two_le {S : Set (Fin 9)} {a b : Fin 9} (h : a ≠ b) (ha : a ∈ S) (hb : b ∈ S) :
    2 ≤ finrank ℝ (Submodule.span ℝ (direction '' S)) := by
  obtain ⟨c, hc⟩ := exists_third a b h
  have := finrank_span_eq_card ((independent hc).comp ![0,1] (by decide))
  rw [Fintype.card_fin] at this
  refine this.ge.trans (Submodule.finrank_mono (Submodule.span_mono ?_))
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩]

theorem one_le {S : Set (Fin 9)} {a : Fin 9} (ha : a ∈ S) :
    1 ≤ finrank ℝ (Submodule.span ℝ (direction '' S)) := by
  obtain ⟨b, hb⟩ : ∃ b, a ≠ b := by clear ha; revert a; decide
  obtain ⟨c, hc⟩ := exists_third a b hb
  have := finrank_span_eq_card ((independent hc).comp ![0] (by decide))
  rw [Fintype.card_fin] at this
  refine this.ge.trans (Submodule.finrank_mono (Submodule.span_mono ?_))
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exact ⟨a, ha, rfl⟩

theorem code_three : ∀ m < 512, rankCode m = 3 → ∃ t ∈ triple,
    m.testBit t.1 = true ∧ m.testBit t.2.1 = true ∧ m.testBit t.2.2 = true := by
  decide +kernel

theorem code_two : ∀ m < 512, rankCode m = 2 →
    ∃ a b : Fin 9, a ≠ b ∧ m.testBit a = true ∧ m.testBit b = true := by
  decide +kernel

theorem code_one : ∀ m < 512, rankCode m = 1 → ∃ a : Fin 9, m.testBit a = true := by
  decide +kernel

/-- The table bounds the rank from below. -/
theorem rankCode_le {S : Set (Fin 9)} {m : ℕ} (hm : m < 512)
    (h : ∀ a : Fin 9, m.testBit a = true → a ∈ S) :
    rankCode m ≤ finrank ℝ (Submodule.span ℝ (direction '' S)) := by
  have lt : rankCode m < 4 := Nat.mod_lt _ (by norm_num)
  obtain e | e | e | e : rankCode m = 0 ∨ rankCode m = 1 ∨ rankCode m = 2 ∨ rankCode m = 3 := by
    omega
  · omega
  · obtain ⟨a, ha⟩ := code_one m hm e
    rw [e]
    exact one_le (h a ha)
  · obtain ⟨a, b, ne, ha, hb⟩ := code_two m hm e
    rw [e]
    exact two_le ne (h a ha) (h b hb)
  · obtain ⟨t, ht, ha, hb, hc⟩ := code_three m hm e
    rw [e]
    exact three_le (triple_det t ht) (h _ ha) (h _ hb) (h _ hc)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank
end
