module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Gain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The magnetic decay survives the change in observation time
and leaves a fourth power of the distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Shell

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut cut_one)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window quadratic_lower scalePrice)
open Source.Motion (D Q D_pos Q_nonneg quadratic_norm)
open Source (quadratic quadratic_nonneg)
open scoped Topology

variable {x y : Point 2} {F : Frame} {w : Window} {n : ℕ}
    {σ L m M a b v d q l K H C r B : ℝ}

theorem radius (hσ : σ ∈ Ioc (0:ℝ) 1) (x : Point 2) :
    σ * (1+‖x‖)^2 ≤ 8 * D σ x := by
  have h₁ := mul_le_mul_of_nonneg_left (quadratic_lower x) hσ.1.le
  have h₂ := mul_nonneg hσ.1.le (sq_nonneg (1-‖x‖))
  unfold D Q
  linarith only [h₁,h₂,hσ.2]

theorem decay (hσ : σ ∈ Ioc (0:ℝ) 1) (hv : v ≤ log (D σ x)) :
    exp (v/32) * (1+σ*Source.quadratic x)^(-(9/4:ℝ)) ≤
      64 * σ^(-(100:ℝ)) * (1+‖x‖)^(-(4:ℝ)) := by
  have hp := D_pos hσ.1.le x
  have hh := log_nonneg (show 1 ≤ D σ x from le_add_of_nonneg_right (Q_nonneg hσ.1.le _))
  have h₀ : 0 < 1+‖x‖ := by positivity
  have ha : exp (v/32) * (D σ x)^(-(9/4:ℝ)) ≤ (D σ x)^(-(2:ℝ)) := by
    rw [rpow_def_of_pos hp,rpow_def_of_pos hp,← exp_add,exp_le_exp]
    linarith only [hv,hh]
  have hu : σ^(-(2:ℝ)) ≤ σ^(-(100:ℝ)) :=
    rpow_le_rpow_of_exponent_ge hσ.1 hσ.2 (by norm_num)
  refine ha.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 64)) (by positivity)))
  rw [rpow_neg hp.le,rpow_neg hσ.1.le,rpow_neg h₀.le]
  norm_num
  have he := pow_le_pow_left₀ (by have := hσ.1; positivity) (radius hσ x) 2
  have := hσ.1
  field_simp
  linarith only [he]

theorem clock (hσ : σ ∈ Ioc (0:ℝ) 1) (hm : 1 ≤ m) (hx : ‖x‖ ≤ exp m)
    (hv : v ≤ log (D σ x)) : v ≤ 3*m := by
  have hh := (quadratic_norm x).trans (pow_le_pow_left₀ (norm_nonneg x) hx 2)
  have he := (mul_le_of_le_one_left (quadratic_nonneg x) hσ.2).trans hh
  have hu : 2 ≤ exp m := by linarith only [add_one_le_exp m,hm]
  refine hv.trans ((log_le_iff_le_exp (D_pos hσ.1.le x)).mpr ?_)
  rw [show 3*m = m+(m+m) by ring,exp_add,exp_add]
  have ht := mul_le_mul_of_nonneg_right hu (sq_nonneg (exp m))
  unfold D Q
  linarith only [he,ht,one_le_pow₀ (one_le_exp (show 0 ≤ m by linarith)) (n := 2)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Shell
end
