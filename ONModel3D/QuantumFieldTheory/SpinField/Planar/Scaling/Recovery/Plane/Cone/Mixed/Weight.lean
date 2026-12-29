module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! The weights for passing mixed differences to a mesh of twice the size.
Each fine difference is the average of a coarse difference and a second fine difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Mixed

def ratio (d : ℕ) : ℝ := (4/5:ℝ)^d / 4

def base (d : ℕ) : ℝ := 4 * (5/8:ℝ)^d * (1 - 2 * ratio d)

def weight (d m n j : ℕ) : ℝ := base d ^ m * ratio d ^ n * (2 - ratio d) ^ j

theorem ratio_positive (d : ℕ) : 0 < ratio d := by
  unfold ratio
  positivity

theorem ratio_le (d : ℕ) : ratio d ≤ 1/4 :=
  div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)

theorem base_positive (d : ℕ) : 0 < base d := by
  have h : 0 < 1 - 2 * ratio d := by linarith [ratio_le d]
  unfold base
  positivity

theorem weight_split (d m n j : ℕ) :
    weight d m n (j+1) + weight d m (n+1) j = 2 * weight d m n j := by
  simp only [weight,pow_succ]
  ring

theorem base_ratio (d : ℕ) : base d * ratio d = (1/2:ℝ)^d * (1 - 2 * ratio d) := by
  have h : (5/8:ℝ)^d * (4/5:ℝ)^d = (1/2:ℝ)^d := by
    rw [← mul_pow]
    norm_num
  unfold base
  rw [← h]
  conv_lhs => rhs; unfold ratio
  ring

theorem ratio_step (d : ℕ) : ratio d = 5 / 4 * ratio (d+1) := by
  simp only [ratio,pow_succ]
  ring

theorem weight_start (d m : ℕ) : weight d m m 0 ≤ ((1/2:ℝ)^d)^m := by
  rw [weight,pow_zero,mul_one,← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg (base_positive _).le (ratio_positive _).le) ?_ _
  rw [base_ratio]
  exact mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (by linarith [ratio_positive d]))

theorem weight_step (d : ℕ) {m n : ℕ} (h : m ≤ n) :
    weight d m n 0 ≤ weight (d+1) m n n := by
  have hr := ratio_positive (d+1)
  have hl := ratio_le (d+1)
  have ha : ratio d ≤ ratio (d+1) * (2 - ratio (d+1)) := by
    rw [ratio_step d]
    nlinarith
  have hb : base d * ratio d ≤ base (d+1) * ratio (d+1) * (2 - ratio (d+1)) := by
    rw [base_ratio,base_ratio,pow_succ,ratio_step d,mul_assoc,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [sq_nonneg (ratio (d+1))]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  calc
    weight d m (m+k) 0 = (base d * ratio d)^m * ratio d^k := by
      simp only [weight,pow_zero,mul_one,mul_pow,pow_add,mul_assoc]
    _ ≤ (base (d+1)*ratio (d+1)*(2-ratio (d+1)))^m *
        (ratio (d+1)*(2-ratio (d+1)))^k := by
      have := base_positive d
      have := ratio_positive d
      have : 0 < 2 - ratio (d+1) := by linarith
      have := base_positive (d+1)
      gcongr
    _ = weight (d+1) m (m+k) (m+k) := by
      simp only [weight,mul_pow,pow_add]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Mixed
end
