module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Statement

/-! Parameters for almost quadratic moments, truncation and the replica experiments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule

open Filter
open scoped Topology

variable {t : ℝ}

def level (t : ℝ) : ℕ := ⌈4 * |Real.log t|⌉₊ + 1
def copies (t : ℝ) : ℕ := ⌈t ^ (-0.00001 : ℝ)⌉₊
def cutoff (t : ℝ) := t ^ (0.023735 : ℝ)
def width (t : ℝ) := t ^ (0.023725 : ℝ)
def factor (t : ℝ) := t ^ (-0.04745 : ℝ)
def size (t : ℝ) := 1 + (level t : ℝ)

theorem level_pos (t : ℝ) : 0 < level t := Nat.succ_pos _

theorem level_one (t : ℝ) : 1 ≤ (level t : ℝ) := by exact_mod_cast level_pos t

theorem level_ge (t : ℝ) : 4 * |Real.log t| ≤ (level t : ℝ) := by
  rw [level,Nat.cast_add,Nat.cast_one]
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

theorem size_one (t : ℝ) : 1 ≤ size t := le_add_of_nonneg_right (by positivity)
theorem size_pos (t : ℝ) : 0 < size t := zero_lt_one.trans_le (size_one t)

theorem exp_level (ht : 0 < t) : Real.exp (-(level t : ℝ)) ≤ t^4 := by
  have h := level_ge t
  have h₀ : -(level t : ℝ) ≤ 4 * Real.log t := by linarith only [h,neg_le_abs (Real.log t)]
  apply (Real.exp_le_exp.mpr h₀).trans_eq
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.exp_natCast_mul,Real.exp_log ht]

theorem copies_pos (ht : 0 < t) : 0 < copies t := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos ht _)
theorem copies_one (ht : 0 < t) : 1 ≤ (copies t : ℝ) := by exact_mod_cast copies_pos ht

theorem cutoff_pos (ht : 0 < t) : 0 < cutoff t := Real.rpow_pos_of_pos ht _
theorem width_pos (ht : 0 < t) : 0 < width t := Real.rpow_pos_of_pos ht _
theorem factor_pos (ht : 0 < t) : 0 < factor t := Real.rpow_pos_of_pos ht _

theorem cutoff_le (ht : 0 < t) (ht' : t ≤ 1) : cutoff t ≤ width t :=
  Real.rpow_le_rpow_of_exponent_ge ht ht' (by norm_num)

theorem width_le (ht : 0 < t) (ht' : t ≤ 1) : width t ≤ 1 :=
  Real.rpow_le_one ht.le ht' (by norm_num)

theorem le_cutoff (ht : 0 < t) (ht' : t ≤ 1) : t ≤ cutoff t := by
  simpa [cutoff] using Real.rpow_le_rpow_of_exponent_ge ht ht'
    (by norm_num : (0.023735:ℝ) ≤ 1)

theorem factor_one (ht : 0 < t) (ht' : t ≤ 1) : 1 ≤ factor t := by
  simpa [factor] using Real.rpow_le_rpow_of_exponent_ge ht ht'
    (by norm_num : (-0.04745:ℝ) ≤ 0)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule
end
