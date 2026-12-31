module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Budget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A unit-radius calibration controls every fixed or moving
aperture. Paying a single inverse power permits a simple
comparison all the way down to the sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame Rate dyadicCost dyadicCost_ge)
open Critical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame}
    {a l r v C q x M : ℝ} {T : Rate F.ν} {ω : Point 2 → ℝ} {z : Site}

def counter (T : Rate ν) (C M : ℝ) :=
  (|T.trace C| + |T.noise C|)*dyadicCost 1 + |M|

theorem counter_nonneg (T : Rate ν) (C M : ℝ) : 0 ≤ counter T C M :=
  add_nonneg (mul_nonneg (by positivity) (zero_le_one.trans (dyadicCost_ge one_pos))) (abs_nonneg _)

theorem counter_le (h : Cloud.Slice F C a q x l) (hc : |F.correction 1 z ω/a| ≤ M)
    (hr : r ∈ Icc l v) (hv : v ≤ 1) (T : Rate F.ν) :
    |F.correction v z ω/a| ≤ counter T C M * r^(-(1:ℝ)) := by
  have hp := (exp_pos _).trans_le (h.scale.trans hr.1)
  have hu := hp.trans_le hr.2
  have ha := h.size
  have he := (exp_le_exp.mpr (by linarith only [h.sign] : -x ≤ -(x/8))).trans h.error
  have hd := zero_le_one.trans (dyadicCost_ge (one_pos : (0:ℝ) < 1))
  have hj := ((h.chain T).slice (hr.1.trans hr.2) (le_refl 1)).correction hu hv
    le_rfl one_pos h.power z ω
  have hk : T.trace C*a + T.noise C*exp (-x) ≤ (|T.trace C| + |T.noise C|)*a := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) ha.le)
      (mul_le_mul (le_abs_self _) he (exp_pos _).le (abs_nonneg _))
  have hm : |F.correction v z ω/a - F.correction 1 z ω/a| ≤
      (|T.trace C| + |T.noise C|)*dyadicCost 1*r^(-(1:ℝ)) := by
    rw [← sub_div,abs_div,abs_of_pos ha,div_le_iff₀ ha]
    refine hj.trans ?_
    rw [mul_right_comm _ _ a,mul_right_comm _ _ a]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hk hd)
      (rpow_le_rpow_of_nonpos hp hr.2 (by norm_num)) (rpow_nonneg hu.le _)
      (by positivity)
  rw [counter,add_mul]
  have hh := abs_sub_le (F.correction v z ω/a) (F.correction 1 z ω/a) 0
  rw [sub_zero,sub_zero] at hh
  exact hh.trans (add_le_add hm
    ((hc.trans (le_abs_self _)).trans (le_mul_of_one_le_right (abs_nonneg _)
      (one_le_rpow_of_pos_of_le_one_of_nonpos hp (hr.2.trans hv) (by norm_num)))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
