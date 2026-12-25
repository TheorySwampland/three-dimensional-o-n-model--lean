module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Opposite
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! The gains on the windows from bounds on dyadic cells. A window meets at most two cells of
the level whose width is comparable, so a power of the width of a cell is a power of the rank. See
positive/insert.md (3), (7) and positive/pinch.md, the section on the notation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten

/-- The dyadic cell of a height at a level. -/
def dyadic (T k h : ℕ) : ℕ := h * 2^k / (T+1)

theorem dyadic_lt {T k h : ℕ} (hh : h ≤ T) : dyadic T k h < 2^k := by
  rw [dyadic, Nat.div_lt_iff_lt_mul (Nat.succ_pos T), mul_comm]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le hh) (by positivity)

/-- The level of the cells which are not shorter than a window. -/
def level (T w : ℕ) : ℕ := Nat.log 2 ((T+1)/w)

theorem level_le {T w : ℕ} (hw : w ≤ T+1) (hw0 : 0 < w) : w * 2^level T w ≤ T+1 := by
  have h1 : (T+1)/w ≠ 0 := (Nat.div_pos hw hw0).ne'
  have h2 := Nat.pow_log_le_self 2 h1
  exact (Nat.mul_le_mul_left w h2).trans (Nat.mul_div_le _ _)

theorem lt_level {T w : ℕ} (hw0 : 0 < w) : T+1 < w * (2 * 2^level T w) := by
  have h1 := Nat.lt_pow_succ_log_self (b := 2) one_lt_two ((T+1)/w)
  rw [Nat.div_lt_iff_lt_mul hw0, pow_succ] at h1
  rw [level]
  linarith

theorem dyadic_window {T w k h : ℕ} (hw : w * 2^k ≤ T+1) (hw0 : 0 < w) :
    dyadic T k h = dyadic T k (h/w*w) ∨ dyadic T k h = dyadic T k (h/w*w) + 1 := by
  have h1 : h/w*w ≤ h := Nat.div_mul_le_self h w
  have h2 : h ≤ h/w*w + w := by
    have := Nat.lt_div_mul_add hw0 (a := h)
    omega
  have h3 : dyadic T k (h/w*w) ≤ dyadic T k h :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ h1)
  have h4 : dyadic T k h ≤ dyadic T k (h/w*w) + 1 := by
    rw [dyadic, dyadic, ← Nat.add_div_right _ (Nat.succ_pos T)]
    refine Nat.div_le_div_right ((Nat.mul_le_mul_right _ h2).trans ?_)
    rw [add_mul]
    exact Nat.add_le_add_left hw _
  omega

/-- A restriction of the columns does not raise a norm. -/
theorem norm_part_le {X Y τ : Type} [Fintype X] [Fintype Y] [DecidableEq Y] [DecidableEq τ] {p : ℝ}
    (hp : 1 < p) (l : Y → τ) (t : τ) (M : Matrix X Y ℝ) : norm p (columnPart l t M) ≤ norm p M := by
  let g : Y → ℝ := fun y => if l y = t then 1 else 0
  have h1 : columnPart l t M = M * diagonal g := by
    refine Matrix.ext fun x y => ?_
    rw [mul_diagonal, columnPart_apply]
    simp only [g]; split_ifs <;> simp
  have hg : top (diagonal g) ≤ 1 := by
    rw [top_le_iff zero_le_one, below_iff (posSemidef_transpose_mul _).isHermitian
      (by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial])]
    intro x
    rw [dot_transpose_mul, smul_mulVec, one_mulVec, dotProduct_smul, one_pow, one_smul]
    simp only [dotProduct, mulVec_diagonal]
    refine sum_le_sum fun p _ => ?_
    simp only [g]
    split_ifs
    · rw [one_mul]
    · rw [zero_mul, mul_zero]; exact mul_self_nonneg _
  rw [h1]
  exact (norm_mul_top_le hp M _).trans (mul_le_of_le_one_right (norm_nonneg p M) hg)

variable {V O : Type} [Fintype V] [DecidableEq V] {b n : ℕ} [Fintype O] {Λ : Scale V}

/-- The cell of the slot `a`. -/
def cell (Λ : Scale V) (k : ℕ) (a : Fin b) (x : Fin b → V) : ℕ := dyadic Λ.T k (Λ.height (x a))

omit [Fintype V] [DecidableEq V] in
theorem cell_window {w k : ℕ} (hw : w * 2^k ≤ Λ.T+1) (hw0 : 0 < w) (a : Fin b) (δ : Fin 3)
    (t : Fin (Λ.T / w + 4)) {x : Fin b → V} (hx : newLabel Λ w a δ x = t) :
    cell Λ k a x = dyadic Λ.T k ((t.val - δ.val)*w) ∨
      cell Λ k a x = dyadic Λ.T k ((t.val - δ.val)*w) + 1 := by
  have h1 : Λ.height (x a) / w = t.val - δ.val := by
    rw [← hx, newLabel]; exact (Nat.add_sub_cancel _ _).symm
  rw [← h1]
  exact dyadic_window hw hw0

omit [Fintype V] [DecidableEq V] [Fintype O] in
/-- A window is covered by two cells. -/
theorem columnPart_window {w k : ℕ} (hw : w * 2^k ≤ Λ.T+1) (hw0 : 0 < w) (a : Fin b) (δ : Fin 3)
    (t : Fin (Λ.T / w + 4)) (K : Matrix O (Fin b → V) ℝ) :
    columnPart (newLabel Λ w a δ) t K =
      columnPart (newLabel Λ w a δ) t (columnPart (cell Λ k a) (dyadic Λ.T k ((t.val-δ.val)*w)) K) +
        columnPart (newLabel Λ w a δ) t
          (columnPart (cell Λ k a) (dyadic Λ.T k ((t.val-δ.val)*w) + 1) K) := by
  refine Matrix.ext fun o x => ?_
  simp only [Matrix.add_apply, columnPart_apply]
  by_cases hx : newLabel Λ w a δ x = t
  · rcases cell_window hw hw0 a δ t hx with h | h <;> simp [hx, h]
  · simp [hx]

omit [Fintype V] [DecidableEq V] in
/-- The width of a cell is a power of the rank. -/
theorem level_decay {r : ℕ} (hr : 0 < r) (hT : (r:ℝ)^(Λ.A/2) ≤ Λ.T + 1) :
    ((1:ℝ)/2)^level Λ.T (width Λ r) ≤ 4 * (r:ℝ)^(-(Λ.A/2)) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have h0 : (0:ℝ) < (r:ℝ)^(-(Λ.A/2)) := Real.rpow_pos_of_pos hr' _
  have hT' : (0:ℝ) < Λ.T + 1 := by positivity
  have h1 : 1 ≤ ((Λ.T:ℝ)+1) * (r:ℝ)^(-(Λ.A/2)) := by
    rw [Real.rpow_neg hr'.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hr' _), one_mul]
    exact hT
  have h2 : (width Λ r : ℝ) ≤ 2 * (((Λ.T:ℝ)+1) * (r:ℝ)^(-(Λ.A/2))) := by
    have h3 := Nat.ceil_lt_add_one (R := ℝ) (a := (Λ.T:ℝ) * (r:ℝ)^(-(Λ.A/2))) (by positivity)
    rw [width]
    linarith
  rcases Nat.eq_zero_or_pos (width Λ r) with hw | hw
  · rw [level, hw, Nat.div_zero, Nat.log_zero_right, pow_zero]
    have h3 : (Λ.T:ℝ) * (r:ℝ)^(-(Λ.A/2)) ≤ 0 := by
      have := Nat.le_ceil ((Λ.T:ℝ) * (r:ℝ)^(-(Λ.A/2)))
      rw [width] at hw
      rwa [hw, Nat.cast_zero] at this
    linarith
  · have h3 : ((Λ.T:ℝ)+1) < width Λ r * (2 * 2^level Λ.T (width Λ r)) := by
      exact_mod_cast lt_level hw
    have h4 : (0:ℝ) < 2^level Λ.T (width Λ r) := by positivity
    rw [one_div, inv_pow, inv_le_comm₀ h4 (by positivity), inv_le_iff_one_le_mul₀ (by positivity)]
    have h5 := mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ 2 * 2^level Λ.T (width Λ r) by positivity)
    have h6 : ((Λ.T:ℝ)+1) * 1 < (Λ.T+1) * (2^level Λ.T (width Λ r) * (4 * (r:ℝ)^(-(Λ.A/2)))) := by
      linarith
    exact (lt_of_mul_lt_mul_left h6 hT'.le).le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
