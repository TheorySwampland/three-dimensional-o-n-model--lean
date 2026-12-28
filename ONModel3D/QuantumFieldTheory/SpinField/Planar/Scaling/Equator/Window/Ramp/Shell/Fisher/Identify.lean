module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Variational
import Mathlib.Tactic.Linarith

/-! Two log densities computing the same observed law agree on
that law, even when their values on unobserved samples can differ. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher

open MeasureTheory Finset

variable {ι Ω : Type} [MeasurableSpace Ω] {R : Dual.Agreement ι Ω}
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Finset ι} {f g : Ω → ℝ}

theorem identify (h : Dual.Density R P Q A f) (k : Dual.Density R P Q A g) :
    f =ᵐ[Q] g := by
  have he : (∫ x, Real.exp (f x - g x) ∂Q) = 1 := by
    have hf := h.formula (fun _ => 1) measurable_const (fun _ _ _ => rfl)
    simp only [integral_const, probReal_univ, one_smul, one_mul] at hf
    rw [k.formula (fun x => Real.exp (f x - g x)) (h.meas.sub k.meas).exp
      (fun x y hxy => by simp only [h.use x y hxy, k.use x y hxy])]
    simp only [← Real.exp_add, sub_add_cancel]
    exact hf.symm
  have hi : Integrable (fun x => Real.exp (f x - g x)) Q := by
    by_contra hj
    rw [integral_undef hj] at he
    exact zero_ne_one he
  have hi' : Integrable (fun x => f x - g x) Q := h.finite.sub k.finite
  have hv : Integrable (fun x => f x - g x + 1) Q :=
    (h.finite.sub k.finite).add (integrable_const _)
  have hz : (∫ x, Real.exp (f x - g x) - (f x - g x + 1) ∂Q) = 0 := by
    rw [integral_sub hi hv, integral_add hi' (integrable_const _),
      integral_sub h.finite k.finite, ← h.compute, ← k.compute, he]
    simp
  have hu : Integrable (fun x => Real.exp (f x - g x) - (f x - g x + 1)) Q := hi.sub hv
  filter_upwards [(integral_eq_zero_iff_of_nonneg
    (fun x => sub_nonneg.mpr (Real.add_one_le_exp _)) hu).mp hz] with x hx
  by_contra hh
  exact (sub_pos.mpr (Real.add_one_lt_exp (sub_ne_zero.mpr hh))).ne' hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher
