module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Newton.Plane
import Bochner.FejerPD

/-!
# The zero transverse frequency

An integrable difference of adjacent slice differences has nonnegative
integral. The finite point forms give positive definiteness, so the
Fourier transform is nonnegative at the origin.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open Critical OrderedPhase MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

namespace Newton

variable {P : FieldLaw 1} {C : ℝ → ℝ} {B t d : ℝ}

/-- The offset form is tested on two copies of each point. -/
private theorem second_pd (ha : Covariance.Axis C) (ht : 0 < t) (hd : 0 ≤ d) :
    IsPositiveDefinite (fun y : Plane =>
      ((diff C t d ‖y‖ - diff C (t+d) d ‖y‖ : ℝ) : ℂ)) := by
  refine ⟨fun x => by simp, ?_⟩
  intro m x c
  have hr := second_nonneg ha ht hd x (fun i => (c i).re)
  have hi := second_nonneg ha ht hd x (fun i => (c i).im)
  simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, add_mul,
    Finset.sum_add_distrib] using add_nonneg hr hi

theorem second_integral_nonneg (h : Covariance.Radial P C B) (ha : Covariance.Axis C)
    (ht : 0 < t) (hd : 0 ≤ d)
    (hi : Integrable (fun y : Plane => diff C t d ‖y‖))
    (hj : Integrable (fun y : Plane => diff C (t+d) d ‖y‖)) :
    (∫ y : Plane, diff C (t+d) d ‖y‖) ≤ ∫ y : Plane, diff C t d ‖y‖ := by
  have hc := ((continuous_diff h ht hd).sub
    (continuous_diff h (add_pos_of_pos_of_nonneg ht hd) hd)).comp
      (continuous_norm (E := Plane))
  have he := pd_l1_fourier_re_nonneg_theorem _ (second_pd ha ht hd)
    (hi.sub hj).ofReal (Complex.continuous_ofReal.comp hc) 0
  rw [Real.fourier_eq] at he
  simpa only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul, integral_complex_ofReal,
    Complex.ofReal_re, integral_sub hi hj, sub_nonneg] using he

end Newton

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
