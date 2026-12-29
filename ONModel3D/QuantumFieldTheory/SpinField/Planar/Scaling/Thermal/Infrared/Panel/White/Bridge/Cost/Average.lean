module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Cost
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Average the finite graph bound over a plan, keeping both supports
fixed. Only the true pinned set depends on the plan. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Cost

open MeasureTheory StatisticalMechanics
open Equator.Window.Bridge (Channel panel)
open NonGaussian.Bridge.Prediction (observedSites misses)
open scoped Classical

variable {Λ : Finset Site} {L R : Equator.Window.Ramp.Panel}
    {E K : Type} [Fintype E] [Fintype K]
    {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

theorem average (ρ : ProbabilityMeasure Ω) (A : Ω → Finset Site)
    (l : L.support ⊆ Λ) (r : R.support ⊆ Λ) (Y : Channel ↥Λ K)
    (g : NonGaussian.Bridge.Graph ↥Λ E) {X M H W : ℝ}
    (hb : ∀ ω, Y.info (panel L X l) (panel R X r) g (observedSites Λ (A ω)) ≤
      (M/X)^2 * 2 * ∑ x : ↥L.support, ∑ y : ↥R.support,
        (H*W*(misses g (observedSites Λ (A ω))
          ⟨x.val,l x.property⟩ ⟨y.val,r y.property⟩).toReal + W^2/H^6)) :
    (∫ ω, Y.info (panel L X l) (panel R X r) g (observedSites Λ (A ω)) ∂ρ.toMeasure) ≤
      (M/X)^2 * 2 * ∑ x : ↥L.support, ∑ y : ↥R.support,
        (H*W*(∫ ω, (misses g (observedSites Λ (A ω))
          ⟨x.val,l x.property⟩ ⟨y.val,r y.property⟩).toReal ∂ρ.toMeasure) + W^2/H^6) := by
  refine (integral_mono (μ := ρ.toMeasure) Integrable.of_finite Integrable.of_finite hb).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun x _ => ?_)
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul,integral_const,
    probReal_univ,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Cost
end
