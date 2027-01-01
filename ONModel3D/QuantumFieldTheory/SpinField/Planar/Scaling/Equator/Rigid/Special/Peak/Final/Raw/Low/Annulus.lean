module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Index
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A summable radial factor is retained on both sides of unit
scale. The difference estimate spends only a small part of the
remaining curvature boost on the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Raw.Radial (Data)
open scoped Topology

variable {d : Data} {u R ℓ : ℝ} {x v : Point 2}


variable {s τ Y Z k a H D C J K ε A A' : ℝ} {m : ℕ}

theorem radius_bound (hr : 0 < R) (he : R ≤ ℓ) (hl : 1 ≤ ℓ) :
    R^(7/8:ℝ) ≤ ℓ*tail R := by
  rw [tail]
  split
  · rename_i h
    exact (rpow_le_rpow_of_exponent_ge hr h (by norm_num : (1/16:ℝ) ≤ 7/8)).trans
      (le_mul_of_one_le_left (by positivity) hl)
  rename_i h
  rw [show (7/8:ℝ) = 15/16 + -(1/16) by norm_num,rpow_add hr]
  exact mul_le_mul_of_nonneg_right
    ((rpow_le_self_of_one_le (le_of_not_ge h) (by norm_num)).trans he) (by positivity)

theorem tiny_bound (hs : 0 < s) (hr : 0 < R) (he : R ≤ 1) (ht : R ≤ 10^6*s) :
    R^(7/8:ℝ) ≤ 10^6*s^(13/16:ℝ)*tail R := by
  rw [tail,ite_eq_left he,show (7/8:ℝ) = 13/16 + 1/16 by norm_num,rpow_add hr]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (rpow_le_rpow hr.le ht (by norm_num : (0:ℝ) ≤ 13/16)).trans ?_
  rw [mul_rpow (by norm_num) hs.le]
  exact mul_le_mul_of_nonneg_right
    (rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)

namespace Index

variable (h : Index s ℓ k)
include h

theorem interior_power (hz : 16*(Z+16) ≤ k) :
    ℓ^4 * (ℓ^Z*ℓ^10) * (ℓ*s^(13/16:ℝ)) ≤ s^(3/4:ℝ) := by
  have hh := h.trade (e := Z+15) (t := 1/16) (by linarith only [hz])
  have hi := mul_le_mul_of_nonneg_right hh (rpow_nonneg h.curve.le (3/4))
  rw [mul_assoc,← rpow_add h.curve,one_mul,
    show (1/16:ℝ)+3/4 = 13/16 by norm_num] at hi
  apply le_trans (le_of_eq ?_) hi
  rw [rpow_add h.positive,show (15:ℝ) = ((15:ℕ):ℝ) by norm_num,rpow_natCast]
  ring

theorem radial_power (hz : 16*(Z+16) ≤ k)
    (hr : 0 < R) (he : R ≤ ℓ) :
    ℓ^4*R^(7/8:ℝ)*(ℓ^Z*boost s ℓ) ≤ s^(3/4:ℝ)*tail R := by
  have ht := h.positive
  have hs := h.curve
  have ht' := tail_pos hr
  have ha := radius_bound hr he h.one
  have hb := rpow_le_rpow_of_exponent_ge hs h.upper (by norm_num : (13/16:ℝ) ≤ 7/8)
  have hc := mul_le_mul ha hb (by positivity) (by positivity)
  have hd := mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ ℓ^4*(ℓ^Z*ℓ^10))
  unfold boost
  refine le_trans (le_of_eq ?_) (hd.trans ?_)
  · ring
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (h.interior_power hz) ht'.le)
  ring

theorem small_power (hz : 16*(Z+16) ≤ k)
    (hr : 0 < R) (he : R ≤ 10^6*s) :
    ℓ^4*R^(7/8:ℝ)*ℓ^Z ≤ 10^6*s^(3/4:ℝ)*tail R := by
  have ht := h.positive
  have hs := h.curve
  have ht' := tail_pos hr
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by norm_num : (0:ℝ) ≤ 10^9) h.large 4) hs.le
  have hr' : R ≤ 1 := by linarith only [hh,he,h.curvature]
  have hv := le_mul_of_one_le_right (rpow_nonneg ht.le Z) (one_le_pow₀ h.one (n := 10))
  have hu := le_mul_of_one_le_left (rpow_nonneg hs.le (13/16)) h.one
  have hi := mul_le_mul_of_nonneg_left (tiny_bound hs hr hr' he)
    (by positivity : 0 ≤ ℓ^4*ℓ^Z)
  refine le_trans (le_of_eq ?_) (hi.trans ?_)
  · ring
  have hp := (mul_le_mul (mul_le_mul_of_nonneg_left hv (pow_nonneg ht.le 4))
    hu (by positivity) (by positivity)).trans (h.interior_power hz)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 10^6)) ht'.le).trans_eq ?_) <;> ring

end Index
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
