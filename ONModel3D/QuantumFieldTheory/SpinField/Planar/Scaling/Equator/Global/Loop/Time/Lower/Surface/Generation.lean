module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Net
public import UniqueCFT.Conformal.Spectrum.Horizontal
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! Uniform generation on compact planar supports implies additivity on every open set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Surface

open Set Filter Real MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open Light (Index Patch)
open Light.Plane (Hilbert origin localNet realize observe compactNet At)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  (hν : IsFreeBoundaryState betaChi ν)
  (hV : (V : Filter Index) ≤ Light.mesh U) (ht : Tendsto t U atTop)

open UniqueCFT.GNS.Spectrum.Completion (Generated)
open Metric

/-- Joint compact readings can be generated using arbitrarily small windows inside the region. -/
def Generation : Prop :=
  ∀ (D : Set ℂ) (T : VonNeumannAlgebra (Hilbert hν hV ht)), IsOpen D →
    (∀ K : Set ℂ, IsCompact K → K ⊆ D →
      ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, localNet hν hV ht (ball z δ) ≤ T) →
    compactNet hν hV ht D ≤ T

variable {hν hV ht} {D : Set ℂ}

theorem Generation.cover (h : Generation hν hV ht)
    {T : VonNeumannAlgebra (Hilbert hν hV ht)} (hd : IsOpen D)
    (hu : ∀ z ∈ D, ∃ E : Set ℂ, IsOpen E ∧ z ∈ E ∧ localNet hν hV ht E ≤ T) :
    compactNet hν hV ht D ≤ T := by
  apply h D T hd
  intro K hK hk
  let c := {E : Set ℂ | IsOpen E ∧ localNet hν hV ht E ≤ T}
  have hc : K ⊆ ⋃₀ c := by
    intro z hz
    obtain ⟨E,he,hz',hE⟩ := hu z (hk hz)
    exact Set.mem_sUnion.mpr ⟨E,⟨he,hE⟩,hz'⟩
  obtain ⟨δ,hδ,hδ'⟩ := lebesgue_number_lemma_of_metric_sUnion (c := c) hK (fun _ he => he.1) hc
  refine ⟨δ,hδ,fun z hz => ?_⟩
  obtain ⟨E,he,hE⟩ := hδ' z hz
  exact (Light.Plane.localNet_mono hν hV ht hE).trans he.2

theorem Generation.generated (h : Generation hν hV ht) :
    Generated (localNet hν hV ht) :=
  ⟨Light.Plane.localNet_mono hν hV ht,fun D _ hd hu =>
    (Light.Plane.localNet_le_compact hν hV ht D).trans (h.cover hd hu)⟩

theorem Generation.eq (h : Generation hν hV ht) (hd : IsOpen D) :
    compactNet hν hV ht D = localNet hν hV ht D :=
  le_antisymm (h.cover hd fun _ hz => ⟨D,hd,hz,le_rfl⟩)
    (Light.Plane.localNet_le_compact hν hV ht D)

theorem Generation.mem (h : Generation hν hV ht) (hd : IsOpen D)
    {P : Patch} {X : Light.Ultra.operators Light.Wave.Layer}
    (hP : At V t D P) (hX : Light.Wave.On V P X) :
    observe hν hV ht X ∈ localNet hν hV ht D := by
  rw [← h.eq hd]
  exact Light.Plane.observe_mem_compact hν hV ht hP hX

end Surface

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
