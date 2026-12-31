module

public import ONModel3D.StatisticalMechanics.Cylinder.Sum.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Green.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Sign
public import ONModel3D.StatisticalMechanics.Cylinder.ZeroMode.Definition
import Mathlib.Tactic

/-! The two arcs of the periodic Green kernel in the units of the
real Fourier coordinates. The constant spatial mode uses an increment
of the field. In particular its summand at time frequency zero vanishes. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sum

open Real
open Shape (wave omega)
open Mehler (half)

variable {ρ : ℝ} {r R M : ℕ}

theorem wave_mode (M : ℕ) (k : Mode) (j : ℤ) :
    wave M (j,k.val) = (2*π*j/M)^2 + omega k ^ 2 := by
  rw [wave,omega,mul_pow (2*π),Energy.length_sq]

theorem wave_constant (M : ℕ) (j : ℤ) :
    wave M (j,0) = (2*π*j/M)^2 := by simp [wave]

theorem phase_re (r M : ℕ) (j : ℤ) :
    (phase r M j).re = Real.cos (2*π*j*((r:ℝ)/2)/M) :=
  Complex.exp_ofReal_mul_I_re _

theorem phase_im (r M : ℕ) (j : ℤ) :
    (phase r M j).im = Real.sin (2*π*j*((r:ℝ)/2)/M) :=
  Complex.exp_ofReal_mul_I_im _

theorem increment (r M : ℕ) (j : ℤ) :
    ‖phase r M j - 1‖ ^ 2 = 2 - 2 * Real.cos (2*π*j*((r:ℝ)/2)/M) := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,phase_norm,
    Complex.normSq_one,map_one,mul_one,phase_re]
  ring

theorem variance_sum (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) (k : Mode) :
    2 * omega k * ((∑' j : ℤ, 1 / wave M (j,k.val)) / M) =
      Mehler.variance (half r k) (half R k) := by
  simp only [wave_mode]
  have hk := Mehler.omega_pos k
  rw [Green.variance_sum hr hR hM hk, ← mul_div_assoc,
    mul_div_mul_left _ _ (mul_pos two_pos hk).ne']
  rfl

theorem cross_sum (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) (k : Mode) :
    2 * omega k * ((∑' j : ℤ, (phase r M j).re / wave M (j,k.val)) / M) =
      Mehler.cross (half r k) (half R k) := by
  simp only [wave_mode,phase_re]
  have hk := Mehler.omega_pos k
  rw [Green.cross_sum hr hR hM hk, ← mul_div_assoc,
    mul_div_mul_left _ _ (mul_pos two_pos hk).ne']
  rfl

theorem difference_sum (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) (hρ : 0 < ρ) :
    (∑' j : ℤ, ‖phase r M j - 1‖ ^ 2 / wave M (j,0)) / M =
      ρ * ZeroMode.joint ρ r R := by
  simp only [wave_constant,increment]
  have he : (r:ℝ)+R = 2*M := by exact_mod_cast hM
  rw [Green.difference_sum hr hR hM,ZeroMode.joint,he]
  have hm := Green.period_pos hr hM
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sum
