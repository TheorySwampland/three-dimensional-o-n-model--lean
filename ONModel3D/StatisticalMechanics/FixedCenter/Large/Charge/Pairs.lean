module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Merge

/-! Two pairings of the first `2 * r` coordinates for an even number `r` of
orthogonal planes. The first turns all planes at once, and the second
exchanges neighbouring planes, continuity/smooth-charge.md, lines 83–92. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open LeeYang PhaseDiagram

variable {N : ℕ+} {r : ℕ}

/-- Consecutive coordinates are paired, up to the coordinate `2 * r`. -/
def pairs (r : ℕ) (hN : 2 * r ≤ N.val) : Pairing N where
  swap c := if h : c.val < 2 * r then
    ⟨if c.val % 2 = 0 then c.val + 1 else c.val - 1, by split_ifs <;> omega⟩ else c
  sign c := if c.val < 2 * r then if c.val % 2 = 0 then -1 else 1 else 0
  involutive c := by
    ext
    by_cases h : c.val < 2 * r
    · by_cases h2 : c.val % 2 = 0
      · have h3 : c.val + 1 < 2 * r := by omega
        have h4 : ¬(c.val + 1) % 2 = 0 := by omega
        simp [h, h2, h3, h4]
      · have h3 : c.val - 1 < 2 * r := by omega
        have h4 : (c.val - 1) % 2 = 0 := by omega
        simp only [h, h2, h3, h4, dite_true, ite_false, ite_true]
        omega
    · simp [h]
  values c := by split_ifs <;> simp
  odd c := by
    by_cases h : c.val < 2 * r
    · by_cases h2 : c.val % 2 = 0
      · have h3 : c.val + 1 < 2 * r := by omega
        have h4 : ¬(c.val + 1) % 2 = 0 := by omega
        simp [h, h2, h3, h4]
      · have h3 : c.val - 1 < 2 * r := by omega
        have h4 : (c.val - 1) % 2 = 0 := by omega
        simp [h, h2, h3, h4]
    · simp [h]
  fixed c h := by
    by_cases hc : c.val < 2 * r
    · rw [ite_eq_left hc] at h
      split_ifs at h <;> norm_num at h
    · rw [dite_eq_right hc]

/-- Coordinates at distance two are paired inside blocks of four. -/
def cross (hr : 2 ∣ r) (hN : 2 * r ≤ N.val) : Pairing N where
  swap c := if h : c.val < 2 * r then
    ⟨if c.val % 4 < 2 then c.val + 2 else c.val - 2, by split_ifs <;> omega⟩ else c
  sign c := if c.val < 2 * r then if c.val % 4 = 0 ∨ c.val % 4 = 3 then -1 else 1 else 0
  involutive c := by
    ext
    by_cases h : c.val < 2 * r
    · by_cases h2 : c.val % 4 < 2
      · have h3 : c.val + 2 < 2 * r := by omega
        have h4 : ¬(c.val + 2) % 4 < 2 := by omega
        simp [h, h2, h3, h4]
      · have h3 : c.val - 2 < 2 * r := by omega
        have h4 : (c.val - 2) % 4 < 2 := by omega
        simp only [h, h2, h3, h4, dite_true, ite_false, ite_true]
        omega
    · simp [h]
  values c := by split_ifs <;> simp
  odd c := by
    by_cases h : c.val < 2 * r
    · by_cases h2 : c.val % 4 < 2
      · have h3 : c.val + 2 < 2 * r := by omega
        by_cases h5 : c.val % 4 = 0
        · have h6 : ¬((c.val + 2) % 4 = 0 ∨ (c.val + 2) % 4 = 3) := by omega
          have h7 : c.val % 4 = 0 ∨ c.val % 4 = 3 := Or.inl h5
          simp only [h, h2, h3, h6, h7, dite_true, ite_false, ite_true, neg_neg]
        · have h6 : (c.val + 2) % 4 = 0 ∨ (c.val + 2) % 4 = 3 := by omega
          have h7 : ¬(c.val % 4 = 0 ∨ c.val % 4 = 3) := by omega
          simp only [h, h2, h3, h6, h7, dite_true, ite_false, ite_true]
      · have h3 : c.val - 2 < 2 * r := by omega
        by_cases h5 : c.val % 4 = 3
        · have h6 : ¬((c.val - 2) % 4 = 0 ∨ (c.val - 2) % 4 = 3) := by omega
          have h7 : c.val % 4 = 0 ∨ c.val % 4 = 3 := Or.inr h5
          simp only [h, h2, h3, h6, h7, dite_true, ite_false, ite_true, neg_neg]
        · have h6 : (c.val - 2) % 4 = 0 ∨ (c.val - 2) % 4 = 3 := by omega
          have h7 : ¬(c.val % 4 = 0 ∨ c.val % 4 = 3) := by omega
          simp only [h, h2, h3, h6, h7, dite_true, ite_false, ite_true]
    · simp [h]
  fixed c h := by
    by_cases hc : c.val < 2 * r
    · rw [ite_eq_left hc] at h
      split_ifs at h <;> norm_num at h
    · rw [dite_eq_right hc]

theorem pairs_val (hN : 2 * r ≤ N.val) {c : Fin N} (h : c.val < 2 * r) :
    ((pairs r hN).swap c).val = if c.val % 2 = 0 then c.val + 1 else c.val - 1 := by
  change (if h : c.val < 2 * r then _ else c : Fin N).val = _
  rw [dite_eq_left h]

theorem cross_val (hr : 2 ∣ r) (hN : 2 * r ≤ N.val) {c : Fin N} (h : c.val < 2 * r) :
    ((cross hr hN).swap c).val = if c.val % 4 < 2 then c.val + 2 else c.val - 2 := by
  change (if h : c.val < 2 * r then _ else c : Fin N).val = _
  rw [dite_eq_left h]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
