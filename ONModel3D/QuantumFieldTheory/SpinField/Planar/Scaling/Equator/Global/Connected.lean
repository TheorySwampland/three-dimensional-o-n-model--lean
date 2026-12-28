module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import UniqueCFT.Selection.Connected
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Vanishing time displacements suffice for connectedness of the
cluster set. Apply the metric result to the Hermite profiles and use
compactness to recover the original topology on the cluster laws. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator

open Filter Set
open scoped Topology

open Critical MeasureTheory NonGaussian TopologicalSpace

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] [MetrizableSpace Z]
  {Y : ℝ → X} {K : Set X} {profile : X → Z}

theorem Trajectory.connected (h : Trajectory Y K) (hK : IsCompact K) (hc : Continuous profile)
    (hi : Function.Injective profile)
    (hs : ∀ (t s : ℕ → ℝ) (P : X), Tendsto t atTop atTop → Tendsto (Y ∘ t) atTop (𝓝 P) →
      Tendsto (fun i => s i - t i) atTop (𝓝 0) → Tendsto (Y ∘ s) atTop (𝓝 P)) :
    IsConnected K := by
  let := metrizableSpaceMetric Z
  let W := profile ∘ Y
  have ht : UniqueCFT.Selection.CompactTail W := by
    intro t ht
    obtain ⟨k, P, hk, hP⟩ := h.compact t ht
    exact ⟨k, profile P, hk, (hc.tendsto P).comp hP⟩
  have realize (t : ℕ → ℝ) (z : Z) (ht : Tendsto t atTop atTop)
      (hz : Tendsto (W ∘ t) atTop (𝓝 z)) : z ∈ profile '' K := by
    obtain ⟨P, hP, k, hk, hY⟩ := h.extract ht
    exact ⟨P, hP, tendsto_nhds_unique ((hc.tendsto P).comp hY) (hz.comp hk.tendsto_atTop)⟩
  have hs' : UniqueCFT.Selection.StableTail W := by
    intro t s z ht hz hd
    obtain ⟨P, _, rfl⟩ := realize t z ht hz
    exact (hc.tendsto P).comp (hs t s P ht (h.lift hc hi ht hz) hd)
  have he : UniqueCFT.Selection.clusterSet W = profile '' K := by
    ext z
    constructor
    · rintro ⟨t, ht, hz⟩
      exact realize t z ht hz
    · rintro ⟨P, hP, rfl⟩
      obtain ⟨t, ht, hY⟩ := (h.mem P).mp hP
      exact ⟨t, ht, (hc.tendsto P).comp hY⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hco : Continuous (profile ∘ (Subtype.val : K → X)) := hc.comp continuous_subtypeVal
  have hem := (hco.isClosedEmbedding (hi.comp Subtype.val_injective)).isEmbedding
  refine ⟨h.nonempty, isPreconnected_iff_preconnectedSpace.mpr ⟨hem.isInducing.isPreconnected_image.mp ?_⟩⟩
  rw [image_univ, range_comp, Subtype.range_val, ← he]
  exact (ht.cluster_connected hs').isPreconnected

theorem clusterLaws_connected {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) : IsConnected (clusterLaws ν S p) := by
  have h := probe_trajectory hν hS hp
  refine h.connected (clusterLaws_compact hν hS hp)
    (ProbabilityMeasure.continuous_map (OrderedPhase.continuous_fieldCoordinates (N := 2))) ?_ ?_
  · exact fun _ _ he => OrderedPhase.fieldLaw_ext_of_coordinates
      (congrArg ProbabilityMeasure.toMeasure he)
  · intro t s P ht hP hd
    have hK := (h.mem P).mpr ⟨t, ht, hP⟩
    simpa only [add_sub_cancel, Function.comp_def, Orbit.timeAct_zero hν hS hp hK] using
      Orbit.tendsto_timeAct hν hS hp ht hP hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator
