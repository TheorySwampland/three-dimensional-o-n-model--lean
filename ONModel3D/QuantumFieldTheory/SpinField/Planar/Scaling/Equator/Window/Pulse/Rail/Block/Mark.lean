module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Marks
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In each period the upper slow interval is centered at its
midpoint. The two lower slow intervals abut its endpoints. The
nominal length of either lower interval is εT/4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail

open Set

structure Cycle (T ε : ℝ) (k : ℕ) : Prop where
  period : 0 < T
  positive : 0 < ε
  small : ε < 1 / 4
  count : 0 < k

namespace Cycle

variable {T ε x : ℝ} {k : ℕ}

def start (T : ℝ) (j : ℕ) : ℝ := T * j

def finish (T : ℝ) (j : ℕ) : ℝ := start T j + T

def early (T : ℝ) (j : ℕ) : ℝ := start T j + T / 4

def late (T : ℝ) (j : ℕ) : ℝ := start T j + 3 * T / 4

def width (T ε : ℝ) := ε * T / 4

def left (T ε : ℝ) (j : ℕ) := start T j + T / 2 - width T ε

def right (T ε : ℝ) (j : ℕ) := start T j + T / 2 + width T ε

theorem index (hk : 0 < k) (hx : x ∈ Icc 0 (T * k)) :
    ∃ j : Fin k, x ∈ Icc (start T j) (finish T j) := by
  induction k with
  | zero => exact False.elim ((lt_irrefl (0 : ℕ)) hk)
  | succ k ih =>
    rcases le_total (T * k) x with h | h
    · refine ⟨⟨k, Nat.lt_succ_self k⟩, h, ?_⟩
      simpa only [start, finish, Nat.cast_succ, mul_add, mul_one] using hx.2
    rcases k.eq_zero_or_pos with rfl | hk'
    · refine ⟨⟨0, Nat.lt_succ_self 0⟩, ?_, ?_⟩
      · simpa only [start, Nat.cast_zero, mul_zero] using hx.1
      · simpa [start, finish] using hx.2
    obtain ⟨j, hj⟩ := ih hk' ⟨hx.1, h⟩
    exact ⟨j.castSucc, hj⟩

variable (c : Cycle T ε k)

include c in
theorem width_bounds : 0 ≤ width T ε ∧ width T ε ≤ T / 2 := by
  have hT := c.period
  have he := c.positive
  unfold width
  exact ⟨by positivity, by linarith only [hT, mul_lt_mul_of_pos_right c.small hT]⟩

include c in
theorem count_bound : (k : ℝ) + k ≤ 8 * (T * k / T) := by
  rw [mul_div_cancel_left₀ _ c.period.ne']
  linarith only [Nat.cast_nonneg (α := ℝ) k]

include c in
theorem length_bound : (k : ℝ) * (2 * width T ε) ≤ ε * (T * k) := by
  have hT := c.period
  have he := c.positive
  unfold width
  linarith only [show 0 ≤ ε * (T * k) by positivity]

def top : Marks (T * k) T ε where
  n := k
  left j := left T ε j
  right j := right T ε j
  order j := by
    unfold left right
    linarith only [c.width_bounds.1]
  count := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans c.count_bound
  length := by
    have he (j : Fin k) : right T ε j - left T ε j = 2 * width T ε := by
      unfold left right
      ring
    simpa only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      c.length_bound
  cover x hx := by
    obtain ⟨j, h₁, h₂⟩ := index c.count hx
    refine ⟨j, start T j + T / 2, ⟨sub_le_self _ c.width_bounds.1,
      le_add_of_nonneg_right c.width_bounds.1⟩, ?_⟩
    unfold finish at h₂
    exact abs_le.mpr ⟨by linarith only [h₁, c.period], by linarith only [h₂, c.period]⟩

def first (T ε : ℝ) (j : Fin (k + k)) :=
  Fin.append (fun i : Fin k => start T i) (fun i : Fin k => finish T i - width T ε) j

def last (T ε : ℝ) (j : Fin (k + k)) :=
  Fin.append (fun i : Fin k => start T i + width T ε) (fun i : Fin k => finish T i) j

theorem lower_length (j : Fin (k + k)) : last T ε j - first T ε j = width T ε := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp only [first, last, Fin.append_left, Fin.append_right, add_sub_cancel_left, sub_sub_cancel]

def bottom : Marks (T * k) T ε where
  n := k + k
  left := first T ε
  right := last T ε
  order j := sub_nonneg.mp ((lower_length j).symm ▸ c.width_bounds.1)
  count := by rw [Nat.cast_add]; exact c.count_bound
  length := by
    simp only [lower_length, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add]
    linarith only [c.length_bound]
  cover x hx := by
    obtain ⟨j, h₁, h₂⟩ := index c.count hx
    refine ⟨Fin.castAdd k j, start T j, ?_, ?_⟩
    · simp [first, last, c.width_bounds.1]
    · unfold finish at h₂
      exact abs_le.mpr ⟨by linarith only [h₁, c.period], by linarith only [h₂]⟩

theorem top_mem {j : Fin k} (hx : x ∈ Icc (left T ε j) (right T ε j)) :
    x ∈ c.top.spread 0 := by
  exact mem_iUnion.mpr ⟨j, by simpa only [sub_zero, add_zero] using! hx⟩

theorem bottom_left {j : Fin k} (hx : x ∈ Icc (start T j) (start T j + width T ε)) :
    x ∈ c.bottom.spread 0 := by
  refine mem_iUnion.mpr ⟨Fin.castAdd k j, ?_⟩
  simpa [bottom, first, last] using hx

theorem bottom_right {j : Fin k} (hx : x ∈ Icc (finish T j - width T ε) (finish T j)) :
    x ∈ c.bottom.spread 0 := by
  refine mem_iUnion.mpr ⟨Fin.natAdd k j, ?_⟩
  simpa only [bottom, first, last, sub_zero, add_zero, Fin.append_right] using hx

end Cycle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail
end
