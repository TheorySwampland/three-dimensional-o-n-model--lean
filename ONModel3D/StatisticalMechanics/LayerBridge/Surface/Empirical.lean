module

public import ONModel3D.StatisticalMechanics.LayerBridge.Face
public import ONModel3D.StatisticalMechanics.Translation
public import ONModel3D.StatisticalMechanics.Resampling
import ONModel3D.StatisticalMechanics.Averaging
import ONModel3D.StatisticalMechanics.PhaseDiagram.Barycenter
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Empirical laws of two Gibbs states translated together along a face,
os/vector/surface.md, lines 42–52. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open MeasureTheory LayerChain
open scoped ENNReal

abbrev State (N : ℕ+) (β : ℝ) :=
  {μ : ProbabilityMeasure (SpinConfiguration N) // IsGibbsState β μ}

variable {N : ℕ+} {β : ℝ}

instance compactState : CompactSpace (State N β) :=
  isCompact_iff_compactSpace.mp (isCompact_gibbs N β)

private theorem continuous_tests (μ : State N β) :
    Continuous (PhaseDiagram.readings μ.val) := by
  apply LipschitzWith.continuous (K := 1)
  refine LipschitzWith.of_dist_le_mul fun F G => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  unfold PhaseDiagram.readings
  rw [← integral_sub (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (G.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact integral_bound μ.val (F - G)

/-- Expectations from a countable dense set of tests distinguish Gibbs laws. -/
private def tests (μ : State N β) (n : ℕ) : ℝ :=
  PhaseDiagram.readings μ.val (TopologicalSpace.denseSeq C(SpinConfiguration N,ℝ) n)

private theorem tests_embedding : Topology.IsEmbedding (tests (N := N) (β := β)) := by
  have hc : Continuous (tests (N := N) (β := β)) := continuous_pi fun n =>
    (ProbabilityMeasure.continuous_integral_continuousMap
      (TopologicalSpace.denseSeq C(SpinConfiguration N,ℝ) n)).comp continuous_subtypeVal
  refine (hc.isClosedEmbedding fun μ ν h =>
    Subtype.ext (PhaseDiagram.readings_injective N ?_)).isEmbedding
  exact (TopologicalSpace.denseRange_denseSeq C(SpinConfiguration N,ℝ)).equalizer
    (continuous_tests μ) (continuous_tests ν) h

instance secondCountableState : SecondCountableTopology (State N β) :=
  (tests_embedding (N := N) (β := β)).secondCountableTopology

instance t2State : T2Space (State N β) :=
  (tests_embedding (N := N) (β := β)).t2Space

private theorem measurable_tests : Measurable (tests (N := N) (β := β)) := by
  refine Measurable.of_eval fun n => ?_
  let F := TopologicalSpace.denseSeq C(SpinConfiguration N,ℝ) n
  have hm : Measurable (fun μ : State N β => μ.val.toMeasure) :=
    measurable_subtypeVal.comp measurable_subtypeVal
  have he (μ : State N β) : tests μ n =
      (∫⁻ σ, ENNReal.ofReal (F σ) ∂μ.val.toMeasure).toReal -
      (∫⁻ σ, ENNReal.ofReal (-F σ) ∂μ.val.toMeasure).toReal :=
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  simp_rw [he]
  exact ((Measure.measurable_lintegral F.continuous.measurable.ennreal_ofReal).comp
    hm).ennreal_toReal.sub ((Measure.measurable_lintegral
      F.continuous.neg.measurable.ennreal_ofReal).comp hm).ennreal_toReal

/-- The inherited measurable structure agrees with the weak Borel structure.
Event probabilities give one inclusion and the countable tests give the other. -/
instance borelState : BorelSpace (State N β) := by
  constructor
  refine le_antisymm ?_ ?_
  · let : MeasurableSpace (State N β) := borel (State N β)
    let : BorelSpace (State N β) := ⟨rfl⟩
    have hc : Continuous (fun μ : State N β => μ.val) := continuous_subtypeVal
    have h := Measure.measurable_of_measurable_coe (fun μ : State N β => μ.val.toMeasure)
      (PhaseDiagram.measurable_event_of_continuous hc)
    have hm : Measurable (fun μ : State N β => μ.val) := h.subtype_mk
    exact hm.comap_le
  · have h := (measurable_tests (N := N) (β := β)).comap_le
    rw [BorelSpace.measurable_eq (α := ℕ → ℝ), ← borel_comap,
      ← (tests_embedding (N := N) (β := β)).eq_induced] at h
    exact h

def moved (x : Site) (μ : State N β) : State N β :=
  ⟨translate x μ.val, gibbs_translate μ.property x⟩

theorem continuous_moved (x : Site) : Continuous (moved (N := N) (β := β) x) :=
  ((continuous_translate x).comp continuous_subtypeVal).subtype_mk fun μ =>
    gibbs_translate μ.property x

def empirical (k : Fin 3) (L : ℕ) (μ ν : State N β) : ProbabilityMeasure (State N β × State N β) :=
  ⟨((face k L).card : ℝ≥0∞)⁻¹ • ∑ x ∈ face k L, Measure.dirac (moved x μ, moved x ν), by
    constructor
    rw [smul_apply, smul_eq_mul, sum_apply]
    simp only [measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by rw [face_card]; positivity) (ENNReal.natCast_ne_top _)⟩

theorem integral_empirical (k : Fin 3) (L : ℕ) (μ ν : State N β)
    {F : State N β × State N β → ℝ} (hf : Continuous F) :
    (∫ z, F z ∂(empirical k L μ ν).toMeasure) =
      (∑ x ∈ face k L, F (moved x μ, moved x ν)) / ((face k L).card : ℝ) := by
  change (∫ z, F z ∂(((face k L).card : ℝ≥0∞)⁻¹ • ∑ x ∈ face k L,
    Measure.dirac (moved x μ, moved x ν))) = _
  rw [integral_smul_measure, integral_finsetSum_measure
    (fun _ _ => hf.integrable_of_hasCompactSupport (.of_compactSpace _)),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_mul_inv, mul_comm]
  exact congrArg (· * _) (Finset.sum_congr rfl fun x _ =>
    integral_dirac' F (moved x μ, moved x ν) hf.stronglyMeasurable)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
end
