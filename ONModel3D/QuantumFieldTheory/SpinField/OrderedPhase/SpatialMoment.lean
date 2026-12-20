module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SpatialShift
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Moving

/-! Joint moment translation invariance of every subsequential field
limit. The lattice translations are chosen for the original real scale
sequence and all tests are moved together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {v : SpinSpace N} {R : ℕ → Scale} {μ : FieldLaw N}

theorem mixedMoment_shift_sample (ht : IsTranslationInvariant ν) (v : SpinSpace N)
    (r : Scale) (a : Site) {n : ℕ} (f : Fin n → SpinTest N) :
    mixedMoment (ν.map (fluctuation v r)) (fun i => spatialShift (samplePoint r a) (f i)) =
      mixedMoment (ν.map (fluctuation v r)) f := by
  rw [mixedMoment_fluctuation,mixedMoment_fluctuation]
  simp only [fluctuation_shift]
  have hc : Continuous (fun σ => ∏ i, fluctuation v r σ (f i)) :=
    (continuous_product f).comp (continuous_fluctuation v r)
  exact (integral_translate (-a) ν hc).symm.trans
    (by rw [(translationInvariant_iff _).mp ht])

theorem mixedMoment_spatialShift (he : InfraredControl β ν) (hβ : 0 < β)
    (hv : magnetization ν = v) (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun j => ν.map (fluctuation v (R j))) μ)
    (u : Point 2) {n : ℕ} (f : Fin n → SpinTest N) :
    mixedMoment μ (fun i => spatialShift u (f i)) = mixedMoment μ f := by
  obtain ⟨a,ha⟩ := exists_tendsto_samplePoint hR u
  have hm := tendsto_mixedMoment_moving he hβ hv hR hl
    (f := fun j i => spatialShift (samplePoint (R j) (a j)) (f i))
    (g := fun i => spatialShift u (f i))
    (fun i => ((continuous_spatialShift (f i)).tendsto u).comp ha)
  exact tendsto_nhds_unique_of_eventuallyEq hm (hl.2 n f).2.2
    (Eventually.of_forall fun j => mixedMoment_shift_sample he.stationary v (R j) (a j) f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
