module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Response
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Comparing two insertions under an associated amplitude law

Both changes have density ratios decreasing in the squared first
coordinates. Their joint weight dominates the pointwise product of
the ratios times the original weight.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored

open Critical Critical.AxialComparison MeasureTheory
open scoped unitInterval

variable {V : Type} {P Q R T : (V → I) → ℝ}

/-- Logarithmic comparison relative to a positive reference weight. -/
def Relative (Q P : (V → I) → ℝ) : Prop :=
  ∀ u v, u ≤ v → Q v * P u ≤ Q u * P v

theorem Relative.ratio (h : Relative Q P) (hp : ∀ u, 0 < P u) :
    Antitone (fun u => Q u / P u) :=
  fun u v e => (div_le_div_iff₀ (hp v) (hp u)).mpr (h u v e)

theorem compare_integrals [Fintype V] (μ : Measure I) [IsProbabilityMeasure μ]
    (hp : BlockPartition P) (hq : Continuous Q) (hr : Continuous R) (ht : Continuous T)
    (hqp : Relative Q P) (hrp : Relative R P) (hm : ∀ u, Q u * R u ≤ P u * T u) :
    (∫ u, Q u ∂Measure.pi fun _ => μ) * (∫ u, R u ∂Measure.pi fun _ => μ) ≤
      (∫ u, P u ∂Measure.pi fun _ => μ) * (∫ u, T u ∂Measure.pi fun _ => μ) := by
  have hc := hq.div hp.continuous fun u => (hp.pos u).ne'
  have hd := hr.div hp.continuous fun u => (hp.pos u).ne'
  have ha := AmplitudeGrid.association μ hp.continuous hc.neg hd.neg
    (fun u => (hp.pos u).le) hp.lattice (hqp.ratio hp.pos).neg (hrp.ratio hp.pos).neg
  have he (F : (V → I) → ℝ) (u) : -(F u / P u) * P u = -F u := by
    rw [neg_mul, div_mul_cancel₀ _ (hp.pos u).ne']
  simp only [Pi.neg_apply, Pi.div_apply, he, integral_neg, neg_mul_neg] at ha
  refine ha.trans (mul_le_mul_of_nonneg_left ?_
    (integral_nonneg fun u => (hp.pos u).le))
  refine integral_mono (((hc.mul hd).mul hp.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (ht.integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
  intro u
  change Q u / P u * (R u / P u) * P u ≤ T u
  rw [mul_assoc, div_mul_cancel₀ _ (hp.pos u).ne', div_mul_eq_mul_div,
    div_le_iff₀ (hp.pos u), mul_comm (T u)]
  exact hm u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored
end
