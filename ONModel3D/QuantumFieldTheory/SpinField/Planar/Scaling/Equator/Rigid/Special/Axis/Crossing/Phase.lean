module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost.Wave
public import UniqueCFT.Analysis.Modular.Borchers.Strip
import Mathlib.Tactic.Ring

/-! Null coordinates make the sign of the exponential on the closed
Lorentz strip explicit. Its upper edge reverses time and longitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing

open Complex UniqueCFT.Modular Turn
open Critical.Rotation (EnergyPoint)
open scoped Real

def exponent (ζ : ℂ) (p : Event) (z : EnergyPoint) : ℂ :=
  exp ζ * (((p.1 + p.2 0) * (z.1 + z.2 0) / 2 : ℝ) : ℂ) +
    exp (-ζ) * (((p.1 - p.2 0) * (z.1 - z.2 0) / 2 : ℝ) : ℂ) +
    ((p.2 1 * z.2 1 : ℝ) : ℂ)

def wave (ζ : ℂ) (p : Event) (z : EnergyPoint) : ℂ :=
  exp (I * exponent ζ p z)

theorem wave_lower (s : ℝ) (p : Event) (z : EnergyPoint) :
    wave s p z = Boost.wave (origin (lorentz s p) z) := by
  simp only [wave,Boost.wave,exponent,origin,lorentz_time,lorentz_longitudinal,
    lorentz_transverse,Real.cosh_eq,Real.sinh_eq,← ofReal_neg,← ofReal_exp]
  congr 1
  push_cast
  ring

theorem wave_upper (s : ℝ) (p : Event) (z : EnergyPoint) :
    wave (s + π * I) p z = Boost.wave (origin (Turn.flip (lorentz s p)) z) := by
  simp only [wave,Boost.wave,exponent,exp_add,exp_pi_mul_I,exp_neg,
    origin,flip_time,flip_longitudinal,flip_transverse,lorentz_time,
    lorentz_longitudinal,lorentz_transverse,Real.cosh_eq,Real.sinh_eq,Real.exp_neg]
  congr 1
  push_cast
  ring

theorem wave_bound {ζ : ℂ} (hζ : ζ ∈ Borchers.strip) {p : Event} (hp : |p.1| < p.2 0)
    {z : EnergyPoint} (hz : |z.2 0| ≤ z.1) : ‖wave ζ p z‖ ≤ 1 := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hζ.1 hζ.2
  have ha := abs_lt.mp hp
  have hb := abs_le.mp hz
  have hu : 0 ≤ p.1 + p.2 0 := neg_le_iff_add_nonneg.mp ha.1.le
  have hv : p.1 - p.2 0 ≤ 0 := sub_nonpos.mpr ha.2.le
  have he : 0 ≤ z.1 + z.2 0 := neg_le_iff_add_nonneg'.mp hb.1
  have hf : 0 ≤ z.1 - z.2 0 := sub_nonneg.mpr hb.2
  rw [wave,norm_exp,Real.exp_le_one_iff,I_mul_re,neg_nonpos]
  simp only [exponent,add_im,mul_im,ofReal_im,ofReal_re,exp_im,neg_im,Real.sin_neg,
    mul_zero,zero_add,add_zero]
  refine add_nonneg (by positivity) (mul_nonneg_of_nonpos_of_nonpos ?_ ?_)
  · exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (neg_nonpos.mpr hs)
  · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hv hf) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing
end
