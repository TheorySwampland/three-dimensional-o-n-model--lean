module

public import ONModel3D.StatisticalMechanics.CenterPlane.Reflection
import ONModel3D.StatisticalMechanics.PhaseDiagram.Dyadic
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReflectShift

/-! Mirror symmetry of the stationary law in center-plane/short.md, lines 7–14.
A dyadic periodic subsequence gives a stationary Gibbs state with all cubic
symmetries. Uniqueness identifies that state without a separate stationarity
assumption on the target law. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open Filter MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical (cubic_torus cubic_of_tendsto)

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem reflects_of_unique (k : Fin 3) (_hg : IsGibbsState β μ)
    (hu : ∀ ν, IsTranslationInvariant ν → IsGibbsState β ν → ν = μ) : Reflects k μ := by
  obtain ⟨ν, φ, _, ht, hs, hg, _⟩ :=
    exists_dyadic_limit (β := β) N (t := fun _ => β) tendsto_const_nhds
  have hc := cubic_of_tendsto ht (Eventually.of_forall fun n => cubic_torus N β (φ n))
  rw [← hu ν hs hg]
  exact hc.axis hs k 0

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
