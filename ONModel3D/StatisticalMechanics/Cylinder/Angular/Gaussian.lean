module

public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Secant
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! The tangent Gaussian transform, including the two normalizing
factors that occur when the time secant is integrated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular

open MeasureTheory Filter
open Direction (layerMean)
open Cylinder.Frame (normal)
open Shape (widths d)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ μ : ℝ} {R j m : ℕ}

open GaussianFourier

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] {q : ℝ}

def volumeFactor (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :=
  (2 * Real.pi) ^ ((Module.finrank ℝ H : ℝ)/2)

theorem volumeFactor_pos (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    0 < volumeFactor H := by unfold volumeFactor; positivity

theorem gaussian_factor (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hq : 0 < q) :
    (Real.pi / (q/2)) ^ ((Module.finrank ℝ H : ℝ)/2) =
      volumeFactor H * q ^ (-((Module.finrank ℝ H : ℝ)/2)) := by
  rw [show Real.pi / (q/2) = 2*Real.pi / q by ring, Real.div_rpow (by positivity) hq.le,
    Real.rpow_neg hq.le,div_eq_mul_inv]
  rfl

theorem gaussian_mass (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] (hq : 0 < q) :
    (∫ z : H, weight q (‖z‖^2)) =
      volumeFactor H * q ^ (-((Module.finrank ℝ H : ℝ)/2)) :=
  (integral_rexp_neg_mul_sq_norm (V := H) (half_pos hq)).trans (gaussian_factor H hq)

theorem integrable_weight (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] (hq : 0 < q) :
    Integrable (fun z : H => weight q (‖z‖^2)) := by
  by_contra hn
  have hp := (integral_undef hn).symm.trans (gaussian_mass H hq)
  exact (mul_pos (volumeFactor_pos H) (Real.rpow_pos_of_pos hq _)).ne hp

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
theorem damped_cos (u z : H) (q : ℝ) :
    (Complex.exp (-((q/2:ℝ) : ℂ) * (‖z‖ : ℂ)^2 + Complex.I * ⟪u,z⟫_ℝ)).re =
      weight q (‖z‖^2) * Real.cos ⟪u,z⟫_ℝ := by
  rw [← Complex.ofReal_pow,← Complex.ofReal_neg,← Complex.ofReal_mul,Complex.exp_re]
  simp only [weight,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,sub_zero,
    add_zero,zero_add,mul_zero]

theorem transform (hq : 0 < q) (u : H) :
    (∫ z : H, weight q (‖z‖^2) * Real.cos ⟪u,z⟫_ℝ) =
      (volumeFactor H * q ^ (-((Module.finrank ℝ H : ℝ)/2))) *
        Real.exp (-(‖u‖^2)/(2*q)) := by
  have hq' : 0 < ((q/2:ℝ) : ℂ).re := half_pos hq
  have he := integral_re (integrable_cexp_neg_mul_sq_norm_add hq' Complex.I u)
  change (∫ z, (Complex.exp _).re) = (∫ z, Complex.exp _).re at he
  simp_rw [damped_cos] at he
  rw [he,integral_cexp_neg_mul_sq_norm_add hq' Complex.I,Complex.I_sq,
    ← gaussian_factor H hq]
  have h : (4:ℂ) * ((q/2:ℝ) : ℂ) = ↑(2*q) := by push_cast; ring
  rw [h, neg_one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_div,
    ← Complex.ofReal_div, ← Complex.ofReal_exp]
  have hd : (Module.finrank ℝ H : ℂ)/2 = ↑((Module.finrank ℝ H : ℝ)/2) := by push_cast; rfl
  rw [hd, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_mul, Complex.ofReal_re]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular
end
