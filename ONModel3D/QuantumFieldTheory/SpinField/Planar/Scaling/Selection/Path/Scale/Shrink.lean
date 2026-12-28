module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A decreasing sequence of time domains. The difference between
successive approximations is charged to the corresponding increase
in the radius of the allowed ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale

def width (a : ℝ) (n : ℕ) : ℝ := a * (1 + (1 / 2 : ℝ) ^ n)

def budget (R : ℝ) (n : ℕ) : ℝ := R / 16 * ((1 / 2 : ℝ) ^ n) ^ 2

def radius (R : ℝ) (n : ℕ) : ℝ := R / 2 * (1 - (1 / 2 : ℝ) ^ n)

/-- Admissible constants for the geometric bounds. -/
structure Small (a C R : ℝ) : Prop where
  positive : 0 < a
  constant : 0 < C
  size : 0 < R
  initial : 64 * C * a ≤ R
  ratio : 32 * C * a ≤ 1

namespace Small

variable {a C R : ℝ} {n : ℕ}

theorem choose (hc : 0 < C) (hr : 0 < R) : ∃ a, Small a C R := by
  have h₁ : 0 < 64 * C := by positivity
  have h₂ : 0 < 32 * C := by positivity
  refine ⟨min (R / (64 * C)) (1 / (32 * C)), by
    exact ⟨by positivity, hc, hr, (le_div_iff₀' h₁).mp (min_le_left _ _),
      (le_div_iff₀' h₂).mp (min_le_right _ _)⟩⟩

theorem width_lower (h : Small a C R) (n : ℕ) : a ≤ width a n :=
  le_mul_of_one_le_right h.positive.le (le_add_of_nonneg_right (by positivity))

theorem width_pos (h : Small a C R) (n : ℕ) : 0 < width a n :=
  h.positive.trans_le (h.width_lower n)

theorem width_upper (h : Small a C R) (n : ℕ) : width a n ≤ 2 * a := by
  have hx : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [hx]) h.positive.le

theorem width_drop (a : ℝ) (n : ℕ) :
    width a n - width a (n+1) = a / 2 * (1 / 2 : ℝ) ^ n := by
  unfold width
  rw [pow_succ]
  ring

theorem width_lt (h : Small a C R) (n : ℕ) : width a (n+1) < width a n := by
  rw [← sub_pos, width_drop]
  have ha := h.positive
  positivity

theorem radius_step (R : ℝ) (n : ℕ) :
    radius R (n+1) - radius R n = R / 4 * (1 / 2 : ℝ) ^ n := by
  unfold radius
  rw [pow_succ]
  ring

theorem radius_lt (h : Small a C R) (n : ℕ) : radius R n < radius R (n+1) := by
  rw [← sub_pos, radius_step]
  have hr := h.size
  positivity

theorem radius_le (h : Small a C R) (n : ℕ) : radius R n ≤ R / 2 :=
  mul_le_of_le_one_right (half_pos h.size).le (sub_le_self _ (by positivity))

theorem budget_nonneg (h : Small a C R) (n : ℕ) : 0 ≤ budget R n :=
  mul_nonneg (div_nonneg h.size.le (by norm_num)) (sq_nonneg _)

theorem step (h : Small a C R) (n : ℕ) :
    budget R n * width a n ≤ (radius R (n+1) - radius R n) *
      (width a n - width a (n+1)) := by
  refine (mul_le_mul_of_nonneg_left (h.width_upper n) (h.budget_nonneg n)).trans_eq ?_
  rw [radius_step, width_drop, budget]
  ring

theorem contract (h : Small a C R) (n : ℕ) :
    4 * C * budget R n * width a (n+1) ≤ budget R (n+1) := by
  refine (mul_le_mul_of_nonneg_left (h.width_upper (n+1))
    (mul_nonneg (mul_nonneg (by norm_num) h.constant.le) (h.budget_nonneg n))).trans ?_
  have he : budget R (n+1) = budget R n / 4 := by
    unfold budget
    rw [pow_succ]
    ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right h.ratio (h.budget_nonneg n)]

end Small

variable {E : Type*} [NormedAddCommGroup E] {u : ℝ → E} {a b C R r t d B : ℝ} {n : ℕ}

/-- The same weighted bound holds when the time domain is narrowed. -/
theorem Window.restrict (h : Window u a r t) (hab : a ≤ b) (hB : 0 ≤ B)
    (hd : d * gap u b r t ≤ B * b * (1+r)) :
    d * gap u a r t ≤ B * a * (1+r) := by
  have he := mul_nonneg hB (mul_nonneg (sub_nonneg.mpr hab) (amount_nonneg u h.time.1))
  apply le_of_mul_le_mul_right _ (h.extend hab).room
  have hi := mul_le_mul_of_nonneg_right hd h.room.le
  unfold gap at hi ⊢
  linarith only [hi, mul_nonneg he h.base.le]

theorem Window.increment (h : Window u (width a (n+1)) r t) (hs : Small a C R)
    (hd : d * gap u (width a n) r t ≤ budget R n * width a n * (1+r)) :
    d ≤ radius R (n+1) - radius R n := by
  have hu := h.extend (hs.width_lt n).le
  apply le_of_mul_le_mul_right (hd.trans _) hu.room
  refine (mul_le_mul_of_nonneg_right (hs.step n) h.base.le).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (hs.radius_lt n).le)
  have hp := h.room
  unfold gap at hp ⊢
  linarith only [hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale
end
