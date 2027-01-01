module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trim.Ends
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Match the physical annulus to the requested approximation accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)

variable {F : Frame} {w : Window} {f g k ω b W : Point 2 → ℝ} {x : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v : ℝ}

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
variable {C D p K L ε : ℝ}

namespace Trim

variable {R E h D' : ℝ} {u₁ u₂ : ℝ → ℝ}

variable {T : Site → ℝ → ℝ} {η N : ℝ}

theorem atRadius (ht : 0 ≤ F.t) (hj : ∀ z, |J z| ≤ 1) (hc : 1 ≤ C)
    (he : η ∈ Ioc (0:ℝ) 1) (hr : C ≤ R)
    (hb : ∀ z, useAt F w i R⁻¹ R z → Approx (R^N) (R^(-(8:ℝ))) (T z))
    (hs : ∀ t ∈ Icc (0:ℝ) (1/2), |total F w (early F R⁻¹ J) i T t| ≤ C*R^(-η))
    (hl : ∀ t ∈ Icc (0:ℝ) (1/2), |total F w (late F R J) i T t| ≤ C*R^(-η)) :
    Approx (50000*R^(N+4)) (50000*C*R^(-η)) (total F w J i T) := by
  have hp := hc.trans hr
  have hx := zero_lt_one.trans_le hp
  have hm := one_le_mul_of_one_le_of_one_le hp (one_le_exp ht)
  refine (attach ((inv_le_one_of_one_le₀ hp).trans hp)
    (weigh hm hj (by positivity) (by positivity) hb) hs hl).mono ?_ ?_
  · rw [rpow_add hx,show R^(4:ℝ) = R^(4:ℕ) by norm_cast]
    linarith only [show 0 ≤ R^4*R^N by positivity]
  rw [mul_assoc (27*9^3:ℝ)]
  have hy : R^(4:ℕ)*R^(-(8:ℝ)) ≤ R^(-η) := by
    rw [← rpow_natCast,← rpow_add hx]
    exact rpow_le_rpow_of_exponent_le hp (by push_cast; linarith only [he.2])
  have hv := le_mul_of_one_le_left (rpow_nonneg hx.le (-η)) hc
  linarith only [hy,hv,rpow_nonneg hx.le (-η)]

theorem bound (ht : 0 ≤ F.t) (hj : ∀ z, |J z| ≤ 1) (hc : 1 ≤ C)
    (he : η ∈ Ioc (0:ℝ) 1) (hN : 1 ≤ N)
    (hb : ∀ R ≥ C, ∀ z, useAt F w i R⁻¹ R z → Approx (R^N) (R^(-(8:ℝ))) (T z))
    (hs : ∀ R ≥ C, ∀ t ∈ Icc (0:ℝ) (1/2), |total F w (early F R⁻¹ J) i T t| ≤ C*R^(-η))
    (hl : ∀ R ≥ C, ∀ t ∈ Icc (0:ℝ) (1/2), |total F w (late F R J) i T t| ≤ C*R^(-η)) :
    Controlled (50000*C^(N+4)) ((N+4)/η) (total F w J i T) := by
  intro r hr
  have hr' := hr.1
  have hη := he.1
  have hC := zero_lt_one.trans_le hc
  let R := C*r^(-(η⁻¹))
  have hR : C ≤ R := le_mul_of_one_le_right hC.le
    (one_le_rpow_of_pos_of_le_one_of_nonpos hr' hr.2 (neg_nonpos.mpr (by positivity)))
  refine Approx.mono (atRadius ht hj hc he hR (hb _ hR) (hs _ hR) (hl _ hR)) ?_ ?_
  · unfold R
    rw [mul_rpow hC.le (by positivity),← rpow_mul hr'.le,
      show -(η⁻¹)*(N+4) = -((N+4)/η) by ring,mul_assoc]
  have hh : R^(-η) ≤ r := by
    refine (rpow_le_rpow_of_nonpos (by positivity) (le_mul_of_one_le_left
      (by positivity : 0 ≤ r^(-(η⁻¹))) hc) (neg_nonpos.mpr hη.le)).trans_eq ?_
    rw [← rpow_mul hr'.le,neg_mul_neg,inv_mul_cancel₀ hη.ne',rpow_one]
  have hy : C ≤ C^(N+4) :=
    (rpow_one C).symm.trans_le (rpow_le_rpow_of_exponent_le hc (by linarith only [hN]))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hy (by norm_num)) hh
    (rpow_nonneg (hC.le.trans hR) _) (by positivity)

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
