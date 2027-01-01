module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A positive angular step has a positive oriented area on the sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Real Metric Biarc
open Bow.Fan (Chart Steady Sweep Wide radialSize)
open Latitude (widths belt)
open scoped RealInnerProductSpace

variable {o a b c r t m j E θ R χ ε : ℝ} {g : Chart} {z w k : ℂ}

theorem size_growth (ho : o ∈ Icc (1:ℝ) 3) (hk : ‖k‖ ≤ 1/50)
    (hs : R ∈ Icc (2/25:ℝ) (51/100)) (hz : z ∈ sphere k R) (hw : w ∈ sphere k R)
    (hχ : χ ∈ Ioc (0:ℝ) (1/10000)) (hd : ‖w-z‖ ≤ R*χ) :
    ‖lift o w-lift o z‖ ≤ 2*χ := by
  have hu := mul_le_mul (small_arc ho hk hs hw).1 (small_arc ho hk hs hz).1
    (by norm_num) ((by norm_num : (0:ℝ) ≤ 4).trans (small_arc ho hk hs hw).1)
  have hx := mul_le_mul_of_nonneg_right hu (sq_nonneg ‖lift o w-lift o z‖)
  rw [lifted_distance] at hx
  apply le_of_sq_le_sq _ (mul_nonneg zero_le_two hχ.1.le)
  have ha := mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans ho.1) ho.2 2)
    (pow_le_pow_left₀ (norm_nonneg _) hd 2) (sq_nonneg _) (by norm_num)
  linarith only [ha,hx,mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (le_trans (by norm_num) hs.1) hs.2 2) (sq_nonneg χ),sq_nonneg χ]

theorem sign_growth (ho : o ∈ Icc (1:ℝ) 3) (hk : ‖k‖ ≤ 1/50)
    (hs : R ∈ Icc (2/25:ℝ) (51/100)) (hz : z ∈ sphere k R) (hw : w ∈ sphere k R)
    (hχ : χ ∈ Ioc (0:ℝ) (1/10000)) (hd : ‖w-z‖ ≤ R*χ)
    (he : area (z-k) (w-k) = R^2*sin χ) :
    (o*R)^2*χ/8 ≤ ⟪skew (pole o k R) (lift o z),lift o w⟫ := by
  have hx := hχ.1
  have h₀ := zero_lt_one.trans_le ho.1
  have hp : 0 < R := lt_of_lt_of_le (by norm_num) hs.1
  have ha := (area_bound k (w-z)).trans (mul_le_mul hk (hd.trans
    (mul_le_mul_of_nonneg_right hs.2 hx.le)) (norm_nonneg _) (by norm_num))
  have hb : -(χ/10) ≤ o^2/2*area k (w-z) := by
    have hu := mul_le_mul (pow_le_pow_left₀ h₀.le ho.2 2) ha (abs_nonneg _) (by norm_num)
    linarith only [hu,hx,mul_le_mul_of_nonneg_left (neg_le_abs (area k (w-z))) (sq_nonneg o)]
  have hh : χ/2 ≤ sin χ := Bow.sin_lower ⟨hx.le,by linarith only [hχ.2,pi_gt_three]⟩
  have hn : 0 ≤ sin χ := by linarith only [hh,hx]
  have hi := mul_nonneg (show 0 ≤ o^2*(‖k‖^2+R^2)/4 by positivity) hn
  have ht := mul_le_mul_of_nonneg_left (show 2*χ/5 ≤
      (1+o^2*(‖k‖^2+R^2)/4)*sin χ+o^2/2*area k (w-z) by linarith only [hh,hi,hb])
    (by positivity : 0 ≤ (o*R)^2)
  have hj := small_arc ho hk hs hz
  have hl := small_arc ho hk hs hw
  have hq : 0 < den o z*den o w :=
    mul_pos (lt_of_lt_of_le (by norm_num) hj.1) (lt_of_lt_of_le (by norm_num) hl.1)
  apply le_of_mul_le_mul_left _ hq
  rw [signed_area o hz hw,he]
  linarith only [ht,mul_le_mul_of_nonneg_right (mul_le_mul hj.2 hl.2
    (le_trans (by norm_num) hl.1) (by norm_num)) (by positivity : 0 ≤ (o*R)^2*χ),
    show 0 < (o*R)^2*χ by positivity]

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
