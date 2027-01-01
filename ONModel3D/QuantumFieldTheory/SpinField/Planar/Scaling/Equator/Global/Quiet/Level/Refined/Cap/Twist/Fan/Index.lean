module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Tree
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The circle is traversed in order in each generation. The two
children of an arc use exactly the same clipping window for the
incoming increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan

open Real Set

variable {k n j : ℕ}

def width (k n : ℕ) : ℝ := 2*π / (count k n : ℝ)

def angle (k n j : ℕ) : ℝ := j * width k n

theorem positive (hk : 0 < k) (n : ℕ) : 0 < width k n := by
  unfold width count
  positivity

theorem level (k n : ℕ) : width k n = width k 0 * (1/2:ℝ)^n := by
  simp only [width,count,pow_zero,mul_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    div_pow,one_pow]
  rw [← div_eq_mul_one_div,div_mul_eq_div_div]

theorem half (k n : ℕ) : width k (n+1) = width k n / 2 := by
  rw [level k (n+1),level k n,pow_succ]
  ring

theorem narrower (hk : 0 < k) (n : ℕ) : width k n ≤ width k 0 := by
  rw [level k n]
  exact mul_le_of_le_one_right (positive hk 0).le (pow_le_one₀ (by norm_num) (by norm_num))

theorem first (k n : ℕ) : angle k n 0 = 0 := by simp [angle]

theorem last (hk : 0 < k) (n : ℕ) : angle k n (count k n) = 2*π := by
  unfold angle width count
  exact mul_div_cancel₀ _ (by positivity)

theorem next (k n j : ℕ) : angle k n (j+1) = angle k n j + width k n := by
  rw [angle,angle,Nat.cast_succ,add_mul,one_mul]

theorem double (k n j : ℕ) : angle k (n+1) (2*j) = angle k n j := by
  rw [angle,angle,Nat.cast_mul,Nat.cast_ofNat,half]
  ring

theorem both (k n j : ℕ) : angle k (n+1) (2*j+1+1) = angle k n (j+1) := by
  rw [show 2*j+1+1 = 2*(j+1) by omega,double]

theorem ends (hk : 0 < k) (hj : j < count k n) :
    0 ≤ angle k n j ∧ angle k n (j+1) ≤ 2*π := by
  have hp := positive hk n
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hp.le,?_⟩
  rw [← last hk n]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hp.le

def parent {α : Type*} (W : ℕ → ℕ → Set α) : ℕ → ℕ → Set α
  | 0, _ => univ
  | n+1, j => W n (j / 2)

theorem even {α : Type*} (W : ℕ → ℕ → Set α) (n j : ℕ) :
    parent W (n+1) (2*j) = W n j := by
  rw [parent,show 2*j/2 = j by omega]

theorem odd {α : Type*} (W : ℕ → ℕ → Set α) (n j : ℕ) :
    parent W (n+1) (2*j+1) = W n j := by
  rw [parent,show (2*j+1)/2 = j by omega]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan
end
