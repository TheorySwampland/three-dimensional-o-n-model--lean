module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Compact
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Application of the two peak limits to probe-normalized magnetic
laws. The compact set of fixed fields is separated using joint Hermite
coordinates. All spacings are included in the trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak

open Critical MeasureTheory NonGaussian Selection.Speed Filter Set
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {F O : Set (FieldLaw 2)} {m : FieldLaw 2 → ℝ} {b : ℝ → ℝ} {t₀ C : ℝ}

/-- On the ambient space of field laws the countable coordinates
supply a continuous test for membership in any compact fixed set. -/
theorem field_gauge (hF : IsCompact F) : Nonempty (Gauge F) := by
  apply exists_gauge (ProbabilityMeasure.continuous_map
    (OrderedPhase.continuous_fieldCoordinates (N := 2))) _ hF
  exact fun _ _ h => OrderedPhase.fieldLaw_ext_of_coordinates
    (congrArg ProbabilityMeasure.toMeasure h)

/-- The same corrected potential and the same small rate work for
every sufficiently deep visit to the selected neighborhood. Use
`Step.increment` to obtain the complete square estimate. -/
theorem StepLimit.probe (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hF : IsCompact F) (hO : ∀ P ∈ F, O ∈ 𝓝 P)
    {E : Correction (law ν S (probeUnit ν S p) ∘ spacing) F O m b t₀}
    (hβ : E.β < 1) (w : Propagation (law ν S (probeUnit ν S p) ∘ spacing) F b t₀ E.β E.ν)
    (h : StepLimit E (fraction w.gain) C) (hC : 0 < C) :
    ∃ U : Set (FieldLaw 2), IsOpen U ∧ F ⊆ U ∧ U ⊆ O ∧
      ∃ E' : Correction (law ν S (probeUnit ν S p) ∘ spacing) F U m b t₀,
        E'.G = E.G ∧ E'.β = E.β ∧ E'.ν ≤ E.ν ∧
        Step E' w.gain (stepGain (fraction w.gain) C) := by
  obtain ⟨d⟩ := field_gauge hF
  exact h.visit w hC hβ d (probe_trajectory hν hS hp) hO

/-- Endpoint monotonicity is available before the identification of
all cluster fields as fixed. That identification then supplies the
square-integrable envelope at every positive rate and mesh step. -/
theorem StepLimit.probe_tail (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hF : IsCompact F) (hO : ∀ P ∈ F, O ∈ 𝓝 P)
    {E : Correction (law ν S (probeUnit ν S p) ∘ spacing) F O m b t₀}
    (hβ : E.β < 1) (w : Propagation (law ν S (probeUnit ν S p) ∘ spacing) F b t₀ E.β E.ν)
    (h : StepLimit E (fraction w.gain) C) (hC : 0 < C) :
    ∃ U : Set (FieldLaw 2), IsOpen U ∧ F ⊆ U ∧ U ⊆ O ∧
      Nondecreasing (law ν S (probeUnit ν S p) ∘ spacing) F U m ∧
      (clusterLaws ν S p ⊆ F → ∀ η ℓ : ℝ, 0 < η → 0 < ℓ →
        Envelope (exponential b t₀ η) ℓ) := by
  obtain ⟨U, hu, hf, ho, E', _, _, _, hs⟩ := h.probe hν hS hp hF hO hβ w hC
  refine ⟨U, hu, hf, ho, hs.increment.nondecreasing, fun hk _ _ hη hℓ => ?_⟩
  exact hs.increment.envelope ((probe_trajectory hν hS hp).eventually_mem
    (fun _ hP => hu.mem_nhds (hf (hk hP)))) hη hℓ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak
