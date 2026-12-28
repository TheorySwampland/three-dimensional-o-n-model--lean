module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The factorial loss in the number of differentiated observations
is canceled by the Euler degree at each integration step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Branch

def rise : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k+1, n => (n+k+1:ℝ) * rise k n

theorem rise_initial (k : ℕ) : rise k 0 = k.factorial := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    rw [rise,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.cast_zero,zero_add]

theorem rise_next (k n : ℕ) : rise (k+1) n = (n+1:ℝ) * rise k (n+1) := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    rw [rise,ih]
    conv_rhs => rw [rise]
    rw [Nat.cast_succ,Nat.cast_succ]
    ring

theorem rise_nonneg (k n : ℕ) : 0 ≤ rise k n := by
  induction k with
  | zero => rw [rise]; exact zero_le_one
  | succ k ih => rw [rise]; positivity

theorem rise_mono (k : ℕ) : Monotone (rise k) := by
  induction k with
  | zero => exact fun _ _ _ => le_rfl
  | succ k ih =>
    intro m n h
    rw [rise,rise]
    exact mul_le_mul (add_le_add_left (add_le_add_left (Nat.cast_le.mpr h) _) _) (ih h)
      (rise_nonneg _ _) (by positivity)

def majorant (C A : ℝ) (k n : ℕ) := C^(k+1) * rise k n * A^n

variable {C A B : ℝ}

theorem majorant_nonneg (hc : 0 ≤ C) (ha : 1 ≤ A) (k n : ℕ) :
    0 ≤ majorant C A k n := by
  have := rise_nonneg k n
  unfold majorant
  positivity

theorem majorant_mono (hc : 0 ≤ C) (ha : 1 ≤ A) (k : ℕ) :
    Monotone (majorant C A k) := by
  intro m n h
  exact mul_le_mul (mul_le_mul_of_nonneg_left (rise_mono k h) (pow_nonneg hc _))
    (pow_le_pow_right₀ ha h) (pow_nonneg (zero_le_one.trans ha) _)
    (mul_nonneg (pow_nonneg hc _) (rise_nonneg _ _))

theorem majorant_step (hc : 0 ≤ C) (ha : 1 ≤ A) (h : C * B ≤ A) (k n : ℕ) :
    majorant C A (k+1) n * B ≤ (n+1:ℝ) * majorant C A k (n+1) := by
  have hm : 0 ≤ (n+1:ℝ) * C^(k+1) * rise k (n+1) * A^n := by
    have := rise_nonneg k (n+1)
    positivity
  calc
    _ = (n+1:ℝ) * C^(k+1) * rise k (n+1) * A^n * (C*B) := by
      rw [majorant,rise_next,pow_succ C (k+1)]
      ring
    _ ≤ (n+1:ℝ) * C^(k+1) * rise k (n+1) * A^n * A :=
      mul_le_mul_of_nonneg_left h hm
    _ = _ := by rw [majorant,pow_succ A n]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Branch
end
