module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Coefficient
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Mixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Factorial normalization of the two spherical moment sequences
in continuity/star.md, lines 15–22. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+}

theorem moment_even (H : SpinSpace N) (k : ℕ) :
    (∫ s : Spin N, ⟪s.val, H⟫_ℝ ^ (2*k) ∂sphereLaw N) / ((2*k).factorial : ℝ) =
      coeff N.val k * (‖H‖ ^ 2) ^ k := by
  induction k with
  | zero => simp [coeff_zero]
  | succ k ih =>
    have hn : 0 < (N.val : ℝ) := Nat.cast_pos.mpr N.pos
    have hd : 0 < (N.val : ℝ) + 2*k := by positivity
    have hk : 0 < ((2*k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h := real_moment_step H (2*k)
    rw [Nat.cast_mul, Nat.cast_ofNat, (div_eq_iff hk.ne').mp ih] at h
    rw [Nat.mul_succ, (eq_div_iff hd.ne').mpr ((mul_comm _ _).trans h),
      Nat.factorial_succ (2*k+1), Nat.factorial_succ (2*k), coeff_succ, pow_succ (‖H‖^2)]
    push_cast
    field_simp
    ring

theorem moment_cross (H v : SpinSpace N) (k : ℕ) :
    (∫ s : Spin N, ⟪s.val, v⟫_ℝ * ⟪s.val, H⟫_ℝ ^ (2*k+1) ∂sphereLaw N) /
        ((2*k+1).factorial : ℝ) =
      ⟪H, v⟫_ℝ * (coeff (N.val+2) k * (‖H‖ ^ 2) ^ k) / N.val := by
  have hn : 0 < (N.val : ℝ) := Nat.cast_pos.mpr N.pos
  have hd : 0 < (N.val : ℝ) + 2*k := by positivity
  have hk : 0 < ((2*k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h := mixed_moment H v k
  rw [(div_eq_iff hk.ne').mp (moment_even H k)] at h
  rw [(eq_div_iff hd.ne').mpr ((mul_comm _ _).trans h), Nat.factorial_succ,
    mul_div_assoc ⟪H, v⟫_ℝ, ← div_mul_eq_mul_div (coeff (N.val+2) k), coeff_shift]
  push_cast
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
