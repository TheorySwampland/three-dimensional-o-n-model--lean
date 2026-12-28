module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Center
import Mathlib.Tactic.Ring

/-!
# Covariance bounded by the positive-field pressure deficit

Given an aligned ratio at most one plus epsilon on the left and
a bounded aligned ratio on the right, the two real readings have
covariance at most four times epsilon times the right ratio and
their two uniform bounds. Only the left reading needs to be even.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge MeasureTheory

variable {V : Type} [Fintype V] [DecidableEq V] {A B F G : Reading V}
    {S T O L H : Finset V} {ε k C D : ℝ}

theorem Ferro.covariance_le (hA : Ferro A) (hB : Ferro B) (ha : Supported L A) (hb : Supported H B)
    (hd : Disjoint (L \ T) (H \ T)) (hl : S ⊆ L) (hr : O ⊆ H)
    (hS : Disjoint S T) (hO : Disjoint O T) (he : 0 ≤ ε)
    (hp : Aligned A S T (1+ε)) (hq : Aligned B O T k)
    (hF : Continuous F) (hf : Supported S F) (hfe : EvenReading F) (hC : ∀ z, |F z| ≤ C)
    (hG : Continuous G) (hg : Supported O G) (hD : ∀ z, |G z| ≤ D) :
    |covariance (A * B) F G| ≤ 4 * k * C * D * ε := by
  have hAB := hA.mul hB
  let X := center A F
  let Y := center (A * B) G
  have hx : Continuous X := continuous_center _ hF
  have hy : Continuous Y := continuous_center _ hG
  have hxs : Supported S X := hf.center _
  have hys : Supported O Y := hg.center _
  have hxy : |join T (signedLaw A X) (signedLaw B Y)| ≤
      (2*C) * (2*D) * join T (excessLaw S A) (pinLaw O B) := by
    refine join_le T (continuous_signedLaw hA.continuous hx)
      (continuous_signedLaw hB.continuous hy) (continuous_excessLaw S hA.continuous)
      (continuous_pinLaw O hB.continuous) (hA.even.signedLaw (hfe.center _))
      (hA.even.excessLaw S) ?_
    intro q hu
    have h₁ := hA.fourier_centered hx hxs (hA.center_abs_le hF hC)
      (hA.center_integral hF) hS hu
    have h₂ := hB.fourier_bound hy hys (hAB.center_abs_le hG hD) hO hu
    rw [abs_mul, mul_mul_mul_comm (2*C)]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
  have hj : 0 < join T (normalized A) (normalized B) := by
    rw [join_normalized hd hA.continuous hB.continuous ha hb]
    exact div_pos hAB.mass_pos (mul_pos hA.mass_pos hB.mass_pos)
  rw [join_signedLaw hd hA hB ha hb hx hy (hxs.mono hl) (hys.mono hr),
    abs_mul, abs_of_pos hj] at hxy
  have hc := (abs_nonneg _).trans (hC 1)
  have hd' := (abs_nonneg _).trans (hD 1)
  rw [hAB.covariance_eq A hF hG]
  refine le_of_mul_le_mul_right (hxy.trans ?_) hj
  refine (mul_le_mul_of_nonneg_left (hA.excess_join_le hB he hS hO hp hq)
    (by positivity : 0 ≤ 2*C*(2*D))).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
