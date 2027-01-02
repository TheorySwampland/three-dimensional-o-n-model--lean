module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Vacuum.Amount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Depth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The positive threshold is chosen once, before the geometric
parameters. Small relative thickness gives all the size constraints
for the comparison sweep at the selected duration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Vacuum

open Real Set
open scoped ENNReal

variable {u d t y w C B ε η : ℝ}

theorem choose (hε : 0 < ε) :
    ∃ η > (0:ℝ), ∀ {y u w : ℝ}, 0 < y → y < η → 0 < w → u ≤ w*y^8 →
      16*u ≤ w*y^2 ∧ 100000*(w*y^2) ≤ w ∧ 1000*(w*y^2) < ε*w := by
  refine ⟨min (1/100000) (ε/1000),by positivity,?_⟩
  intro y u w hy ht hw hu
  obtain ⟨ha,hb⟩ := lt_min_iff.mp ht
  have hl : y ≤ 1 := by linarith only [ha]
  have hh : y^2 ≤ y := by rw [sq]; exact mul_le_of_le_one_right hy.le hl
  have hg : 16*y^6 ≤ 1 := by
    have hv := pow_le_pow_of_le_one hy.le hl (show 1 ≤ (6:ℕ) by decide)
    rw [pow_one] at hv
    linarith only [ha,hv]
  refine ⟨?_,?_,?_⟩
  · linarith only [hu,mul_le_mul_of_nonneg_left hg (show 0 ≤ w*y^2 by positivity)]
  · linarith only [mul_le_mul_of_nonneg_left hh hw.le,mul_lt_mul_of_pos_left ha hw]
  linarith only [mul_le_mul_of_nonneg_left hh hw.le,mul_lt_mul_of_pos_left hb hw]

def root (t : ℝ) := t^((1:ℝ)/8)

theorem root_mem (ht : t ∈ Ioc (0:ℝ) 1) : root t ∈ Ioc (0:ℝ) 1 :=
  ⟨Real.rpow_pos_of_pos ht.1 _,Real.rpow_le_one ht.1.le ht.2 (by norm_num)⟩

theorem power (ht : 0 < t) : (root t)^8 = t := by
  rw [root,← Real.rpow_mul_natCast ht.le]
  norm_num

theorem bound {k n N : ℕ} {c : ℝ} (hk : 0 < k) (hc : c ≤ 1/16)
    (h : Fan.Height k N c u) (hn : n ≤ N) :
    u ≤ Fan.width k n * (root (Fan.relative N n))^8 := by
  rw [power (Fan.relative_mem N n).1]
  refine (h.controls hn).2.trans (mul_le_mul_of_nonneg_right ?_ (Fan.relative_mem N n).1.le)
  exact mul_le_of_le_one_left (Fan.positive hk n).le (by linarith only [hc])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Vacuum
end
