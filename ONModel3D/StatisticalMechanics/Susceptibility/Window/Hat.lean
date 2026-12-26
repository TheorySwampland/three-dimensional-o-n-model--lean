module

public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Level
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Definition

/-! The two time profiles and their normalized cross-correlation from
response/slice.md. The inner hat and the plateau of the outer hat give
exact reconstruction at short time differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window

open PhaseDiagram.Threshold

variable {p n : ℕ} {L : Side}

/-- The inner triangular profile. -/
def a (n : ℕ) (t : ZMod p) : ℝ := max (1 - (level t : ℝ) / n) 0

/-- The outer profile, with a plateau of radius twice the inner radius. -/
def c (n : ℕ) (t : ZMod p) : ℝ := min (max (3 - (level t : ℝ) / n) 0) 1

theorem a_nonneg (n : ℕ) (t : ZMod p) : 0 ≤ a n t := le_max_right _ _

theorem a_le_one (n : ℕ) (t : ZMod p) : a n t ≤ 1 :=
  max_le (sub_le_self _ (by positivity)) zero_le_one

theorem c_nonneg (n : ℕ) (t : ZMod p) : 0 ≤ c n t :=
  le_min (le_max_right _ _) zero_le_one

theorem c_le_one (n : ℕ) (t : ZMod p) : c n t ≤ 1 := min_le_right _ _

@[simp] theorem a_neg (n : ℕ) (t : ZMod p) : a n (-t) = a n t := by
  simp only [a, level_neg]

@[simp] theorem c_neg (n : ℕ) (t : ZMod p) : c n (-t) = c n t := by
  simp only [c, level_neg]

@[simp] theorem a_zero (n : ℕ) : a n (0 : ZMod p) = 1 := by
  simp [a]

theorem a_eq_zero (hn : 0 < n) {t : ZMod p} (ht : n ≤ level t) : a n t = 0 := by
  exact max_eq_right (sub_nonpos.mpr ((one_le_div (by positivity : (0 : ℝ) < n)).mpr
    (by exact_mod_cast ht)))

theorem c_eq_zero (hn : 0 < n) {t : ZMod p} (ht : 3 * n ≤ level t) : c n t = 0 := by
  have h : (3 : ℝ) ≤ (level t : ℝ) / n :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mpr (by exact_mod_cast ht)
  rw [c, max_eq_right (sub_nonpos.mpr h), min_eq_left zero_le_one]

theorem c_eq_one (hn : 0 < n) {t : ZMod p} (ht : level t ≤ 2 * n) : c n t = 1 := by
  have h : (level t : ℝ) / n ≤ 2 :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < n)).mpr (by exact_mod_cast ht)
  exact min_eq_right (le_max_of_le_left (by linarith only [h]))

/-- Sum of the inner hat over the time cycle. -/
def mass (p n : ℕ) [NeZero p] : ℝ := ∑ t : ZMod p, a n t

/-- Weight assigned to the time difference of two edges. -/
def W (n : ℕ) [NeZero p] (s : ZMod p) : ℝ :=
  (∑ t : ZMod p, a n t * c n (t+s)) / mass p n

theorem mass_pos (p : ℕ) [NeZero p] (_hn : 0 < n) : 0 < mass p n := by
  apply Finset.sum_pos' (fun t _ => a_nonneg n t)
  exact ⟨0, Finset.mem_univ _, by rw [a_zero]; exact zero_lt_one⟩

variable [NeZero p]

theorem W_nonneg (hn : 0 < n) (s : ZMod p) : 0 ≤ W n s :=
  div_nonneg (Finset.sum_nonneg fun t _ =>
    mul_nonneg (a_nonneg n t) (c_nonneg n (t+s))) (mass_pos p hn).le

theorem W_le_one (hn : 0 < n) (s : ZMod p) : W n s ≤ 1 := by
  rw [W, div_le_iff₀ (mass_pos p hn), one_mul]
  exact Finset.sum_le_sum fun t _ => mul_le_of_le_one_right (a_nonneg n t) (c_le_one n (t+s))

theorem W_one (hn : 0 < n) {s : ZMod p} (hs : level s ≤ n) : W n s = 1 := by
  rw [W, div_eq_iff (mass_pos p hn).ne', one_mul, mass]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : n ≤ level t
  · rw [a_eq_zero hn ht, zero_mul]
  rw [c_eq_one hn ((level_add_le t s).trans (by omega)), mul_one]

theorem W_zero (p : ℕ) [NeZero p] (hn : 0 < n) : W n (0 : ZMod p) = 1 :=
  W_one hn (by simp)

theorem W_neg (n : ℕ) (s : ZMod p) : W n (-s) = W n s := by
  rw [W, W]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun t => ?_
  change a n t * c n (t + -s) = a n (-t) * c n (-t + s)
  rw [a_neg, show -t + s = -(t + -s) by abel, c_neg]

/-- Simultaneously shifting the two hats produces the desired time kernel.
This holds on each fixed graph before taking expectations. -/
theorem sum_shift (hn : 0 < n) (x y : ZMod p) :
    ∑ d, a n (x+d) * c n (y+d) = mass p n * W n (y-x) := by
  rw [W, mul_div_cancel₀ _ (mass_pos p hn).ne']
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun d => ?_
  simp only [Equiv.coe_addLeft, show x + d + (y - x) = y + d by abel]

/-- Gradient of a potential depending on the first coordinate alone. -/
def gradient (φ : ZMod L.val → ℝ) (e : Cube L × Fin 3) : ℝ :=
  φ (FixedCenter.Large.target (project L) e 0) - φ (e.1 0)

/-- Time-dependent edge table. The variable d shifts the origin of time. -/
def mask (w : ZMod L.val → ℝ) (d : ZMod L.val) (φ : ZMod L.val → ℝ)
    (e : Cube L × Fin 3) : ℝ :=
  w (e.1 2 + d) * gradient φ e

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window
end
