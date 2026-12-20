module

public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Relative entropy for a strictly positive continuous density,
os/vector/surface.md, lines 98–105, equation (7). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior

open MeasureTheory InformationTheory

theorem klDiv_eq_log {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : X → ℝ}
    (hc : Continuous f) (hp : ∀ x, 0 < f x)
    (he : P = Q.withDensity (fun x => ENNReal.ofReal (f x))) :
    klDiv P Q = ENNReal.ofReal (∫ x, Real.log (f x) ∂P) := by
  have hac : P ≪ Q := he.symm ▸ withDensity_absolutelyContinuous _ _
  have hr : P.rnDeriv Q =ᵐ[Q] fun x => ENNReal.ofReal (f x) := by
    rw [he]
    exact Measure.rnDeriv_withDensity Q hc.measurable.ennreal_ofReal
  have hl : llr P Q =ᵐ[P] fun x => Real.log (f x) := by
    filter_upwards [hac.ae_eq hr] with x hx
    rw [llr, hx, ENNReal.toReal_ofReal (hp x).le]
  have hi : Integrable (fun x => Real.log (f x)) P :=
    (hc.log fun x => (hp x).ne').integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [klDiv_of_ac_of_integrable hac (hi.congr hl.symm), integral_congr_ae hl,
    probReal_univ, probReal_univ, add_sub_cancel_right]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior
end
