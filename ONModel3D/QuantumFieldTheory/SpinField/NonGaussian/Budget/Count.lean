module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Segment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact length and cost accounting for any ordered selection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget

/-- B in growth/budget.md (4). This includes the short intervals. -/
def gapLength (k N : ℕ) (L : List Segment) : ℝ :=
  (N : ℝ) - k * (longCount L : ℝ)

/-- Z in (4), with no rounding of the susceptibility increments. -/
def gapGain (x : ℕ → ℝ) (N : ℕ) (L : List Segment) : ℝ :=
  x N - x 0 - longGain x L

variable {x : ℕ → ℝ} {η C : ℝ} {k₀ k J N : ℕ} {s : Segment} {L : List Segment}

theorem longCount_cons :
    longCount (s :: L) = if s.long then longCount L + 1 else longCount L := by
  cases h : s.long <;> simp [longCount, h]

theorem shortCount_cons :
    shortCount (s :: L) = if s.long then shortCount L else shortCount L + 1 := by
  cases h : s.long <;> simp [shortCount, h]

theorem longGain_cons :
    longGain x (s :: L) = (if s.long then x s.v - x s.u else 0) + longGain x L := by
  simp [longGain]

theorem Admissible.length_le (h : Admissible x η k₀ k J N L) :
    k * longCount L + k₀ * shortCount L ≤ N := by
  induction L generalizing N with
  | nil => simp [longCount, shortCount]
  | cons s L ih =>
    have ht := ih h.tail
    have hv := h.bounded s List.mem_cons_self
    have hs := h.valid s List.mem_cons_self
    rw [longCount_cons, shortCount_cons]
    unfold Segment.Valid at hs
    split at hs <;> rename_i hl <;> simp [hl, Nat.mul_add] <;>
      omega

theorem Admissible.long_length_le (h : Admissible x η k₀ k J N L) :
    (k : ℝ) * longCount L ≤ N := by
  exact_mod_cast (Nat.le_trans (Nat.le_add_right _ _) h.length_le)

theorem Admissible.gap_nonneg (h : Admissible x η k₀ k J N L) :
    0 ≤ gapLength k N L :=
  sub_nonneg.mpr h.long_length_le

/-- The second bound of (4), before replacing the count by N/k. -/
theorem Admissible.longGain_le (h : Admissible x η k₀ k J N L) (hg : Growth x C) :
    longGain x L ≤ 2 * ((N : ℝ) - gapLength k N L) + C * longCount L := by
  unfold gapLength
  simp only [sub_sub_cancel]
  induction L generalizing N with
  | nil => simp [longGain, longCount]
  | cons s L ih =>
    have ht := ih h.tail
    have hs := h.valid s List.mem_cons_self
    rw [longCount_cons, longGain_cons]
    unfold Segment.Valid at hs
    split at hs
    · rename_i hl
      rw [ite_eq_left hl, ite_eq_left hl, Nat.cast_add, Nat.cast_one]
      have huv : s.u ≤ s.v := by omega
      have he : (s.u : ℝ) + k = s.v := by exact_mod_cast hs.1
      linarith only [hg huv, he, ht]
    · rename_i hl
      simpa [hl] using ht

/-- (3) is charged on each actual long interval. -/
theorem Admissible.totalCost_eq (h : Admissible x η k₀ k J N L) (c τ : ℝ) :
    totalCost x c τ L = longGain x L / 2 - τ * (k * (longCount L : ℝ)) + c * shortCount L := by
  induction L generalizing N with
  | nil => simp [totalCost, longGain, longCount, shortCount]
  | cons s L ih =>
    have hs := h.valid s List.mem_cons_self
    rw [totalCost_cons, longCount_cons, shortCount_cons, longGain_cons, ih h.tail, Segment.cost]
    unfold Segment.Valid at hs
    split at hs
    · rename_i hl
      have he : (s.v : ℝ) - s.u = k := by rw [← hs.1, Nat.cast_add, add_sub_cancel_left]
      simp only [hl, ↓reduceIte, Nat.cast_add, Nat.cast_one, he]
      ring
    · rename_i hl
      simp [hl]
      ring

theorem Admissible.cost_add_short (h : Admissible x η k₀ k J N L) (c d τ : ℝ) :
    totalCost x (c + d) τ L = totalCost x c τ L + d * shortCount L := by
  rw [h.totalCost_eq, h.totalCost_eq]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget
end
