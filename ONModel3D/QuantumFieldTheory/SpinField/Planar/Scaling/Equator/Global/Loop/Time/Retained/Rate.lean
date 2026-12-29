module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Index.Definition
import Mathlib.Tactic.Linarith

/-! Absorb radial growth and the logarithmic length into two sixteenth
powers, and estimate the seam at the same polygon resolution. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained

open Real Set

variable {α w L : ℝ} {n : ℕ}

theorem radial_rate (ha : 0 < α) (ha' : α < 1/64) (hn : 2 ≤ n)
    (hw : w ∈ Ioc (0:ℝ) 1) (hL : log ((n:ℝ)*w*(1/12)) = L) (hl : 0 < L) :
    exp (α*L) * ((n:ℝ)^(1/4:ℝ) * (1+L)) ≤ 17 * (n:ℝ)^(3/8:ℝ) := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast Nat.le_trans (by decide : 1 ≤ 2) hn
  have hp := zero_lt_one.trans_le h₁
  have hu : L ≤ log (n:ℝ) := by
    rw [← hL]
    have hm := mul_pos hp hw.1
    exact log_le_log (mul_pos hm (by norm_num))
      ((mul_le_of_le_one_right hm.le (by norm_num : (1:ℝ)/12 ≤ 1)).trans
        (mul_le_of_le_one_right hp.le hw.2))
  have he : exp (α*L) ≤ (n:ℝ)^(1/16:ℝ) := by
    rw [rpow_def_of_pos hp,mul_comm,exp_le_exp]
    exact mul_le_mul hu (by linarith) ha.le (log_nonneg h₁)
  have hh := log_le_sub_one_of_pos (rpow_pos_of_pos hp (1/16))
  rw [log_rpow hp] at hh
  have hg : 1+L ≤ 17 * (n:ℝ)^(1/16:ℝ) := by linarith only [hh,hu,hl]
  refine (mul_le_mul he (mul_le_mul_of_nonneg_left hg (rpow_nonneg hp.le _))
    (mul_nonneg (rpow_nonneg hp.le _) (by linarith)) (rpow_nonneg hp.le _)).trans_eq ?_
  rw [mul_left_comm ((n:ℝ)^(1/4:ℝ)) 17,mul_left_comm ((n:ℝ)^(1/16:ℝ)) 17,
    ← rpow_add hp,← rpow_add hp]
  norm_num

theorem seam_rate (ha' : α < 1/64) (hn : 256 ≤ n) :
    Index.opening n * (n:ℝ)^(4+2*α) ≤ (n:ℝ)^(-(1/2):ℝ) := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast Nat.le_trans (by decide : 1 ≤ 256) hn
  rw [Index.opening,← rpow_add (zero_lt_one.trans_le h₁)]
  exact rpow_le_rpow_of_exponent_le h₁ (by linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained
end
