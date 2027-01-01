module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Central
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Outer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A common angular envelope for the entire annulus, independent
of the particular patch center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width width_pos)
open scoped Topology

variable {t s u R q a r L : ℝ} {x : Point 2}

def envelope (n u : ℝ) :=
  if n ≤ 1 then n^(7/8:ℝ) else n^(-(19/20:ℝ)) + n^(33/20:ℝ)/(1+u*n^2)^2

theorem envelope_pos {n : ℝ} (hn : 0 < n) (hu : 0 ≤ u) : 0 < envelope n u := by
  unfold envelope
  split <;> positivity

structure Between (r n : ℝ) : Prop where
  positive : 0 < n
  lower : n ≤ 20*r
  upper : r ≤ 20*n

theorem Region.between (e : Region s u R x) :
    Between (length s ‖x‖) (length s R) := by
  have hw := width_pos e.curve
  refine ⟨div_pos e.positive hw,?_,?_⟩
  · rw [length,length,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [e.radial.1]) hw.le
  rw [length,length,← mul_div_assoc]
  exact div_le_div_of_nonneg_right e.radial.2 hw.le

namespace Between

variable {n : ℝ} (b : Between r n)
include b

theorem near (hr : 0 < r) (hh : r ≤ 1) (hu : 0 ≤ u) :
    r^(7/8:ℝ) ≤ 20*envelope n u := by
  have hn := b.positive
  rw [envelope]
  split
  · refine (rpow_le_rpow hr.le b.upper (by norm_num : (0:ℝ) ≤ 7/8)).trans ?_
    rw [mul_rpow (by norm_num) hn.le]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
  next h =>
    have ht := rpow_le_one hr.le hh (by norm_num : (0:ℝ) ≤ 7/8)
    have he : n⁻¹ ≤ n^(-(19/20:ℝ)) := by
      rw [← Real.rpow_neg_one]
      exact rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by norm_num)
    have hk : 1 ≤ 20*n⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ hn]
      linarith only [b.lower,hh]
    exact ht.trans (hk.trans (mul_le_mul_of_nonneg_left
      (he.trans (le_add_of_nonneg_right (by positivity))) (by norm_num)))

theorem high (hr : 1 ≤ r) (hu : 0 ≤ u) : r^(-(19/20:ℝ)) ≤ 20*envelope n u := by
  have hn := b.positive
  have hp := zero_lt_one.trans_le hr
  rw [envelope]
  split
  next h =>
    have ht := rpow_le_one_of_one_le_of_nonpos hr (by norm_num : -(19/20:ℝ) ≤ 0)
    have hh := self_le_rpow_of_le_one hn.le h (by norm_num : (7/8:ℝ) ≤ 1)
    linarith only [ht,hr,b.upper,hh]
  next h =>
    have he := rpow_le_rpow hn.le b.lower (by norm_num : (0:ℝ) ≤ 19/20)
    rw [mul_rpow (by norm_num) hp.le] at he
    have hc := he.trans (mul_le_mul_of_nonneg_right
      (rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (by norm_num))
    rw [rpow_neg hp.le,rpow_neg hn.le,← div_eq_mul_inv,← one_div,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact hc

theorem central (hr : 1 ≤ r) (hu : 0 ≤ u) :
    r^(33/20:ℝ)/(1+u*r^2)^2 ≤ 10^8 * envelope n u := by
  have hn := b.positive
  have hp := zero_lt_one.trans_le hr
  have hi : r^(33/20:ℝ) ≤ 400*n^(33/20:ℝ) := by
    refine (rpow_le_rpow hp.le b.upper (by norm_num : (0:ℝ) ≤ 33/20)).trans ?_
    rw [mul_rpow (by norm_num) hn.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 20)
      (by norm_num : (33/20:ℝ) ≤ 2)).trans_eq (by norm_num)
  rw [envelope]
  split
  next h =>
    have hh : 1 ≤ (1+u*r^2)^2 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    refine (div_le_self (by positivity) hh).trans (hi.trans ?_)
    exact mul_le_mul (by norm_num)
      (rpow_le_rpow_of_exponent_ge hn h (by norm_num)) (by positivity) (by positivity)
  next h =>
    have he : 1+u*n^2 ≤ 400*(1+u*r^2) := by
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le b.lower 2) hu]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) (by positivity))
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have hj := mul_le_mul hi (pow_le_pow_left₀ (by positivity) he 2)
      (by positivity) (by positivity)
    linarith only [hj,show 0 ≤ n^(33/20:ℝ)*(1+u*r^2)^2 by positivity]

end Between
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial
end
