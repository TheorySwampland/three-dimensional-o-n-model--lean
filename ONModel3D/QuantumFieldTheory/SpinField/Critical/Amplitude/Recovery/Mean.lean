module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Saturation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Isotropic

/-! Transport one-site saturation between isotropic laws with the
same projected record, continuity/resample.md. Only the exchange of
the two hidden axes is used to compare the unweighted means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Activation (pr measurable_pr)
open scoped Topology

variable {N : ℕ+} {i j : Fin N}

variable {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem square_integral_swap (hμ : IsIsotropic μ) (i j : Fin N) (x : Site) :
    (∫ τ, (square i τ x).val ∂μ.toMeasure) = ∫ τ, (square j τ x).val ∂μ.toMeasure := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j i)
  have hu (τ : SpinConfiguration N) : (rotateConfig U τ x).val i = (τ x).val j := by
    change (τ x).val (Equiv.swap j i i) = _
    rw [Equiv.swap_apply_right]
  have hc : Continuous fun τ => (square i τ x).val :=
    continuous_subtypeVal.comp ((continuous_apply x).comp (continuous_square i))
  have he := congrArg (fun ρ : ProbabilityMeasure (SpinConfiguration N) =>
    ∫ τ, (square i τ x).val ∂ρ.toMeasure) (hμ U)
  rw [rotateLaw,ProbabilityMeasure.toMeasure_map,integral_map
    (rotateConfig U).measurable.aemeasurable hc.aestronglyMeasurable] at he
  simpa only [square,coordinate,hu] using he.symm

theorem twice_square_integral (h : i ≠ j) (hμ : IsIsotropic μ) (x : Site) :
    2 * (∫ τ, (square i τ x).val ∂μ.toMeasure) =
      ∫ U, length U x ^ 2 ∂μ.toMeasure.map (pr i j) := by
  have hl : Continuous fun U : Activation.Record i j => length U x ^ 2 :=
    ((continuous_apply x).comp (continuous_length i j)).pow 2
  have hc (a : Fin N) : Continuous fun τ => (square a τ x).val :=
    continuous_subtypeVal.comp ((continuous_apply x).comp (continuous_square a))
  rw [two_mul]
  nth_rw 2 [square_integral_swap hμ i j x]
  rw [← integral_add ((hc i).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hc j).integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_map (measurable_pr i j).aemeasurable hl.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun τ => sum_square h τ x)

theorem square_integral_eq (h : i ≠ j) (hμ : IsIsotropic μ) (hν : IsIsotropic ν)
    (hp : μ.toMeasure.map (pr i j) = ν.toMeasure.map (pr i j)) (x : Site) :
    (∫ τ, (square i τ x).val ∂μ.toMeasure) = ∫ τ, (square i τ x).val ∂ν.toMeasure := by
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  rw [twice_square_integral h hμ x,twice_square_integral h hν x,hp]

theorem Saturated.transfer (hs : Saturated i j β μ)
    (h : i ≠ j) (hμ : IsIsotropic μ) (hν : IsIsotropic ν)
    (hp : μ.toMeasure.map (pr i j) = ν.toMeasure.map (pr i j)) :
    Saturated i j β ν := by
  intro x
  rw [← square_integral_eq h hμ hν hp x]
  apply (hs x).congr'
  filter_upwards with D
  have hc := continuous_prediction i j β (continuous_atSite D x)
  rw [← integral_map (measurable_pr i j).aemeasurable hc.aestronglyMeasurable,hp,
    integral_map (measurable_pr i j).aemeasurable hc.aestronglyMeasurable]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
