module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
import NonzeroQFT.Hermite
import IsingI.LawUnique
import Mathlib.Topology.MetricSpace.PiNat

/-! Uniqueness of weak limits on the strong dual. As in IsingI.LawUnique,
the joint Hermite coordinates distinguish fields. The continuous synthesis
of finitely many scalar fields gives the required σ-compactness. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+}

open Set
open ConstructiveQFT.Model.Ising3D.ScalingLimit (TemperedField hermiteBasis hermiteExpansion)

theorem field_sigmaCompactSpace (N : ℕ+) : SigmaCompactSpace (Field N) := by
  have : SigmaCompactSpace TemperedField := IsingI.temperedField_sigmaCompactSpace
  have hs : Function.Surjective (Critical.assemble (N := N)) :=
    fun ω => ⟨fun i => Critical.component i ω,Critical.assemble_component ω⟩
  exact isSigmaCompact_univ_iff.mp (hs.range_eq ▸ isSigmaCompact_range
    (Critical.continuous_assemble N))

def fieldProbe (i : Fin N × ℕ) : SpinTest N :=
  Critical.componentTest i.1 (hermiteBasis i.2)

@[expose] def fieldCoordinates (ω : Field N) (i : Fin N × ℕ) : ℝ := ω (fieldProbe i)

theorem continuous_fieldCoordinates : Continuous (fieldCoordinates (N := N)) :=
  continuous_pi fun i => continuous_eval_const (fieldProbe i)

theorem fieldCoordinates_injective : Function.Injective (fieldCoordinates (N := N)) := by
  intro ω η h
  have he (i : Fin N) : Critical.component i ω = Critical.component i η := by
    ext f
    apply HasSum.unique _ ((Critical.component i η).hasSum (hermiteExpansion f))
    apply ((Critical.component i ω).hasSum (hermiteExpansion f)).congr_fun
    intro k
    have hk : Critical.component i ω (hermiteBasis k) = Critical.component i η (hermiteBasis k) :=
      congrFun h (i,k)
    rw [map_smul,map_smul,hk]
  exact (Critical.assemble_component ω).symm.trans
    ((congrArg Critical.assemble (funext he)).trans (Critical.assemble_component η))

/-- The countable family of joint Hermite coefficients determines the law. -/
theorem fieldLaw_ext_of_coordinates {μ ν : FieldLaw N}
    (he : μ.toMeasure.map fieldCoordinates = ν.toMeasure.map fieldCoordinates) : μ = ν := by
  have hc := continuous_fieldCoordinates (N := N)
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite _ ?_ isPiSystem_isClosed (fun A hA => ?_) (by simp)
  · rw [BorelSpace.measurable_eq (α := Field N),borel_eq_generateFrom_isClosed]
  have hs := (field_sigmaCompactSpace N).isSigmaCompact_univ.of_isClosed_subset hA (subset_univ _)
  have hm : MeasurableSet (fieldCoordinates '' A) := by
    obtain ⟨K,hK,hcov⟩ := hs.image hc
    rw [← hcov]
    exact MeasurableSet.iUnion fun k => (hK k).measurableSet
  have ha := congrArg (fun ρ : Measure (Fin N × ℕ → ℝ) => ρ (fieldCoordinates '' A)) he
  simpa only [Measure.map_apply hc.measurable hm,fieldCoordinates_injective.preimage_image] using ha

/-- The weak topology of joint laws is Hausdorff without assuming a
metric on the strong dual. -/
theorem fieldLaw_t2Space (N : ℕ+) : T2Space (FieldLaw N) := by
  apply T2Space.of_injective_continuous _ (ProbabilityMeasure.continuous_map
    (continuous_fieldCoordinates (N := N)))
  exact fun _ _ h => fieldLaw_ext_of_coordinates (congrArg ProbabilityMeasure.toMeasure h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
