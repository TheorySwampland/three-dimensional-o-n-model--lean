module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Event
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! The wedge reflection on the joint spectral space conjugates the
coefficient and reverses transverse momentum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open MeasureTheory
open Critical.Rotation (EnergyPoint Plane)
open NonGaussian.Harmonic QFTInfra.Foundation
open scoped ComplexConjugate

/-- Keep the first spatial component and reverse the transverse one. -/
def transverseReflection : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if i = (1 : Fin 2) then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

@[simp] theorem transverseReflection_zero (y : Plane) : transverseReflection y 0 = y 0 := by
  simp [transverseReflection, show (0 : Fin 2) ≠ 1 by decide]

@[simp] theorem transverseReflection_one (y : Plane) : transverseReflection y 1 = -y 1 := by
  simp [transverseReflection]

def reflectedFrequency : EnergyPoint → EnergyPoint :=
  Spectrum.rotate transverseReflection

variable {G : Point 2 → ℝ} {σ : Measure EnergyPoint}

theorem reflectedFrequency_preserving (h : Spectrum.Law G σ) (hr : Spectrum.Radial G) :
    MeasurePreserving reflectedFrequency σ σ :=
  ⟨(Spectrum.continuous_rotate transverseReflection).measurable, h.rotate_eq hr transverseReflection⟩

def reflected (h : Spectrum.Law G σ) (hr : Spectrum.Radial G) (X : Lp ℂ 2 σ) : Lp ℂ 2 σ :=
  star (pullback (reflectedFrequency_preserving h hr) X)

theorem reflected_apply (h : Spectrum.Law G σ) (hr : Spectrum.Radial G) (X : Lp ℂ 2 σ) :
    ⇑(reflected h hr X) =ᵐ[σ] fun z => conj (X (reflectedFrequency z)) := by
  filter_upwards [Lp.coeFn_star (pullback (reflectedFrequency_preserving h hr) X),
    pullback_apply (reflectedFrequency_preserving h hr) X] with z hz hw
  exact hz.trans (congrArg (starRingEnd ℂ) hw)

theorem norm_reflected (h : Spectrum.Law G σ) (hr : Spectrum.Radial G) (X : Lp ℂ 2 σ) :
    ‖reflected h hr X‖ = ‖X‖ := by
  let Y := pullback (reflectedFrequency_preserving h hr) X
  calc
    ‖reflected h hr X‖ = ‖Y‖ := by
      apply Lp.norm_eq_norm_of_ae_eq
      filter_upwards [Lp.coeFn_star Y] with z hz
      change ‖(star Y : Lp ℂ 2 σ) z‖ = ‖Y z‖
      rw [hz]
      exact Complex.norm_conj _
    _ = ‖X‖ := (pullback (reflectedFrequency_preserving h hr)).norm_map X

private theorem origin_reflected (p : Turn.Event) (z : EnergyPoint) :
    -Turn.origin p (reflectedFrequency z) = Turn.origin (Turn.flip p) z := by
  simp only [Turn.origin, reflectedFrequency, Spectrum.rotate, transverseReflection_zero,
    transverseReflection_one, Turn.flip_time, Turn.flip_longitudinal, Turn.flip_transverse]
  ring

private theorem conj_wave (r : ℝ) : conj (Boost.wave r) = Boost.wave (-r) := by
  rw [Boost.wave, Boost.wave, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg, neg_mul, mul_neg]

theorem reflected_transform (h : Spectrum.Law G σ) (hr : Spectrum.Radial G)
    (w : Turn.Event → ℝ) (X : Lp ℂ 2 σ)
    (hX : ⇑X =ᵐ[σ] fun z => ∫ p : Turn.Event, (w p : ℂ) * Boost.wave (Turn.origin p z)) :
    ⇑(reflected h hr X) =ᵐ[σ]
      fun z => ∫ p : Turn.Event, (w p : ℂ) * Boost.wave (Turn.origin (Turn.flip p) z) := by
  filter_upwards [reflected_apply h hr X,
    (reflectedFrequency_preserving h hr).quasiMeasurePreserving.ae_eq_comp hX] with z hz hw
  simp only [Function.comp_apply] at hw
  rw [hz, hw, ← integral_conj]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal, conj_wave, origin_reflected]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
