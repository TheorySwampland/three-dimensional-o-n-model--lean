module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Merge
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.IntervalCases

/-! Two anticommuting structures on the first 852 coordinates, a single plane,
and the interaction of neighbouring spins in a layer. The first structure
turns 426 orthogonal planes, continuity/smooth-charge.md, lines 83–92. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open LeeYang PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+}

/-- Consecutive coordinates are paired. -/
def planes (hN : 852 ≤ N.val) : Pairing N where
  swap c := if h : c.val < 852 then
    ⟨if c.val % 2 = 0 then c.val + 1 else c.val - 1, by split_ifs <;> omega⟩ else c
  sign c := if c.val < 852 then if c.val % 2 = 0 then -1 else 1 else 0
  involutive c := by
    ext
    by_cases h : c.val < 852
    · by_cases h2 : c.val % 2 = 0
      · have h3 : c.val + 1 < 852 := by omega
        have h4 : ¬(c.val + 1) % 2 = 0 := by omega
        simp [h, h2, h3, h4]
      · have h3 : c.val - 1 < 852 := by omega
        have h4 : (c.val - 1) % 2 = 0 := by omega
        simp only [h, h2, h3, h4, dite_true, ite_false, ite_true]
        omega
    · simp [h]
  values c := by split_ifs <;> simp
  odd c := by
    by_cases h : c.val < 852
    · by_cases h2 : c.val % 2 = 0
      · have h3 : c.val + 1 < 852 := by omega
        have h4 : ¬(c.val + 1) % 2 = 0 := by omega
        simp [h, h2, h3, h4]
      · have h3 : c.val - 1 < 852 := by omega
        have h4 : (c.val - 1) % 2 = 0 := by omega
        simp [h, h2, h3, h4]
    · simp [h]
  fixed c h := by
    by_cases hc : c.val < 852
    · rw [ite_eq_left hc] at h
      split_ifs at h <;> norm_num at h
    · rw [dite_eq_right hc]

/-- Coordinates at distance two are paired inside blocks of four. -/
def blocks (hN : 852 ≤ N.val) : Pairing N where
  swap c := if h : c.val < 852 then
    ⟨if c.val % 4 < 2 then c.val + 2 else c.val - 2, by split_ifs <;> omega⟩ else c
  sign c := if c.val < 852 then if c.val % 4 = 0 ∨ c.val % 4 = 3 then -1 else 1 else 0
  involutive c := by
    ext
    by_cases h : c.val < 852
    · by_cases h2 : c.val % 4 < 2
      · have h3 : c.val + 2 < 852 := by omega
        have h4 : ¬(c.val + 2) % 4 < 2 := by omega
        simp [h, h2, h3, h4]
      · have h3 : c.val - 2 < 852 := by omega
        have h4 : (c.val - 2) % 4 < 2 := by omega
        simp only [h, h2, h3, h4, dite_true, ite_false, ite_true]
        omega
    · simp [h]
  values c := by split_ifs <;> simp
  odd c := by
    by_cases h : c.val < 852
    · by_cases h2 : c.val % 4 < 2
      · have h3 : c.val + 2 < 852 := by omega
        by_cases h5 : c.val % 4 = 0
        · have h6 : ¬((c.val + 2) % 4 = 0 ∨ (c.val + 2) % 4 = 3) := by omega
          have h7 : c.val % 4 = 0 ∨ c.val % 4 = 3 := Or.inl h5
          simp only [h, h2, h3, h6, h7, dite_true, ite_false, ite_true, neg_neg]
        · have h6 : (c.val + 2) % 4 = 0 ∨ (c.val + 2) % 4 = 3 := by omega
          have h7 : ¬(c.val % 4 = 0 ∨ c.val % 4 = 3) := by omega
          simp only [h, h2, h3, h6, h7, dite_true, ite_false, ite_true]
      · have h3 : c.val - 2 < 852 := by omega
        by_cases h5 : c.val % 4 = 3
        · have h6 : ¬((c.val - 2) % 4 = 0 ∨ (c.val - 2) % 4 = 3) := by omega
          have h7 : c.val % 4 = 0 ∨ c.val % 4 = 3 := Or.inr h5
          simp only [h, h2, h3, h6, h7, dite_true, ite_false, ite_true, neg_neg]
        · have h6 : (c.val - 2) % 4 = 0 ∨ (c.val - 2) % 4 = 3 := by omega
          have h7 : ¬(c.val % 4 = 0 ∨ c.val % 4 = 3) := by omega
          simp only [h, h2, h3, h6, h7, dite_true, ite_false, ite_true]
    · simp [h]
  fixed c h := by
    by_cases hc : c.val < 852
    · rw [ite_eq_left hc] at h
      split_ifs at h <;> norm_num at h
    · rw [dite_eq_right hc]

theorem planes_val (hN : 852 ≤ N.val) {c : Fin N} (h : c.val < 852) :
    ((planes hN).swap c).val = if c.val % 2 = 0 then c.val + 1 else c.val - 1 := by
  change (if h : c.val < 852 then _ else c : Fin N).val = _
  rw [dite_eq_left h]

theorem blocks_val (hN : 852 ≤ N.val) {c : Fin N} (h : c.val < 852) :
    ((blocks hN).swap c).val = if c.val % 4 < 2 then c.val + 2 else c.val - 2 := by
  change (if h : c.val < 852 then _ else c : Fin N).val = _
  rw [dite_eq_left h]

theorem planes_blocks_swap (hN : 852 ≤ N.val) (c : Fin N) :
    (planes hN).swap ((blocks hN).swap c) = (blocks hN).swap ((planes hN).swap c) := by
  by_cases h : c.val < 852
  · have hc : c.val % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have h1 : ((blocks hN).swap c).val < 852 := by
      rw [blocks_val hN h]
      split_ifs <;> omega
    have h2 : ((planes hN).swap c).val < 852 := by
      rw [planes_val hN h]
      split_ifs <;> omega
    ext
    rw [planes_val hN h1, blocks_val hN h2, blocks_val hN h, planes_val hN h]
    split_ifs <;> omega
  · have h1 : (blocks hN).swap c = c := dite_eq_right h
    have h2 : (planes hN).swap c = c := dite_eq_right h
    rw [h1, h2, h1]

theorem planes_blocks_sign (hN : 852 ≤ N.val) (c : Fin N) :
    (blocks hN).sign c * (planes hN).sign ((blocks hN).swap c) =
      -((planes hN).sign c * (blocks hN).sign ((planes hN).swap c)) := by
  by_cases h : c.val < 852
  · have h1 : (blocks hN).swap c = ⟨if c.val % 4 < 2 then c.val + 2 else c.val - 2,
        by split_ifs <;> omega⟩ := dite_eq_left h
    have h2 : (planes hN).swap c = ⟨if c.val % 2 = 0 then c.val + 1 else c.val - 1,
        by split_ifs <;> omega⟩ := dite_eq_left h
    rw [h1, h2]
    change (if c.val < 852 then _ else _ : ℝ) *
      (if (if c.val % 4 < 2 then c.val + 2 else c.val - 2) < 852 then
        if (if c.val % 4 < 2 then c.val + 2 else c.val - 2) % 2 = 0 then -1 else 1 else 0) =
      -((if c.val < 852 then _ else _) *
        (if (if c.val % 2 = 0 then c.val + 1 else c.val - 1) < 852 then
          if (if c.val % 2 = 0 then c.val + 1 else c.val - 1) % 4 = 0 ∨
            (if c.val % 2 = 0 then c.val + 1 else c.val - 1) % 4 = 3 then -1 else 1 else 0))
    rw [ite_eq_left h, ite_eq_left h]
    have hc : c.val % 4 = 0 ∨ c.val % 4 = 1 ∨ c.val % 4 = 2 ∨ c.val % 4 = 3 := by omega
    rcases hc with e | e | e | e
    all_goals
      split_ifs <;> first | omega | norm_num
  · have h1 : (blocks hN).sign c = 0 := ite_eq_right h
    have h2 : (planes hN).sign c = 0 := ite_eq_right h
    rw [h1, h2, zero_mul, zero_mul, neg_zero]

theorem planes_sign_sq (hN : 852 ≤ N.val) (c : Fin N) :
    (blocks hN).sign c * (blocks hN).sign c = (planes hN).sign c * (planes hN).sign c := by
  change (if c.val < 852 then if c.val % 4 = 0 ∨ c.val % 4 = 3 then (-1:ℝ) else 1 else 0) *
    (if c.val < 852 then if c.val % 4 = 0 ∨ c.val % 4 = 3 then -1 else 1 else 0) =
    (if c.val < 852 then if c.val % 2 = 0 then -1 else 1 else 0) *
      (if c.val < 852 then if c.val % 2 = 0 then -1 else 1 else 0)
  split_ifs <;> norm_num

/-- The pair of complex structures on the first 852 coordinates. -/
def quaternion (hN : 852 ≤ N.val) : Pair N where
  first := (planes hN).turn
  second := (blocks hN).turn
  square x := by
    ext c
    rw [Pairing.turn_op, Pairing.turn_op, Pairing.turn_op, Pairing.turn_op, Pairing.odd,
      Pairing.odd, Pairing.involutive, Pairing.involutive]
    linear_combination (-(x c)) * planes_sign_sq hN c
  anti x := by
    ext c
    change (blocks hN).turn.op ((planes hN).turn.op x) c = -((planes hN).turn.op ((blocks hN).turn.op x) c)
    rw [Pairing.turn_op, Pairing.turn_op, Pairing.turn_op, Pairing.turn_op, planes_blocks_swap]
    linear_combination (x ((blocks hN).swap ((planes hN).swap c))) * planes_blocks_sign hN c

/-- One plane of two coordinates. -/
def plane {i j : Fin N} (hij : i ≠ j) : Pairing N where
  swap c := if c = i then j else if c = j then i else c
  sign c := if c = i then -1 else if c = j then 1 else 0
  involutive c := by
    by_cases h : c = i
    · subst c
      rw [ite_eq_left rfl, ite_eq_right hij.symm, ite_eq_left rfl]
    · by_cases h' : c = j
      · subst c
        rw [ite_eq_right h, ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right h, ite_eq_right h', ite_eq_right h, ite_eq_right h']
  values c := by split_ifs <;> simp
  odd c := by
    by_cases h : c = i
    · subst c
      simp [hij.symm]
    · by_cases h' : c = j
      · subst c
        simp [h]
      · simp [h, h']
  fixed c h := by
    by_cases hi : c = i
    · rw [ite_eq_left hi] at h
      norm_num at h
    · by_cases hj : c = j
      · rw [ite_eq_right hi, ite_eq_left hj] at h
        norm_num at h
      · rw [ite_eq_right hi, ite_eq_right hj]

theorem plane_op {i j : Fin N} (hij : i ≠ j) (x : SpinSpace N) :
    (plane hij).turn.op x = WithLp.toLp 2 fun c => if c = i then -x j else if c = j then x i else 0 := by
  ext c
  rw [Pairing.turn_op]
  change (if c = i then (-1:ℝ) else if c = j then 1 else 0) * x (if c = i then j else if c = j then i else c) =
    if c = i then -x j else if c = j then x i else 0
  by_cases hi : c = i
  · simp only [hi, ite_true, neg_one_mul]
  · by_cases hj : c = j
    · simp only [hj, hij.symm, ite_true, ite_false, one_mul]
    · simp only [hi, hj, ite_false, zero_mul]

theorem plane_link {i j : Fin N} (hij : i ≠ j) (t : ℂ) (x y : SpinSpace N) :
    (plane hij).turn.link t x y = (⟪x, y⟫_ℝ : ℂ) +
      (Complex.cosh t - 1) * ((x i * y i + x j * y j : ℝ) : ℂ) +
      Complex.I * Complex.sinh t * ((x i * y j - x j * y i : ℝ) : ℂ) := by
  have h1 : ⟪(plane hij).turn.op x, (plane hij).turn.op y⟫_ℝ = x i * y i + x j * y j := by
    rw [plane_op, plane_op, Pairing.inner_eq_sum, Finset.sum_eq_add i j hij]
    · simp [hij.symm, add_comm]
    · intro c _ hc
      simp [hc.1, hc.2]
    · simp
    · simp
  have h2 : ⟪x, (plane hij).turn.op y⟫_ℝ = x j * y i - x i * y j := by
    rw [plane_op, Pairing.inner_eq_sum, Finset.sum_eq_add i j hij]
    · simp [hij.symm]
      ring
    · intro c _ hc
      simp [hc.1, hc.2]
    · simp
    · simp
  rw [Turn.link, h1, h2]
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
