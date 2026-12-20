module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.TensorEdge

/-! Compact exhaustion in os/time.md (8). A fixed time cutoff
turns the slice integral into a continuous functional on all tests,
while spatial and basepoint cutoffs stay inside the original compact
time-gap projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open OSReconstruction OSReconstruction.OSIIChapterV OSReconstruction.OSIIChapterVI
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open MeasureTheory Filter QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open scoped Topology Distributions Matrix.Norms.Operator LineDeriv

variable {k : ℕ} {A : OSIITimeContinuationStage 2 k}

theorem timeEdge_of_compact {T : Test 2 (k+1) →L[ℂ] ℂ}
    (ha : ∀ t ∈ section43TimeStrictPositiveRegion k, osiiPositiveRealTimeEmbed t ∈ A.carrier)
    (hc : ∀ f : Test 2 (k+1), HasCompactSupport ⇑f →
      (∀ x ∈ tsupport ⇑f, reducedTimeProjectionCLM 2 k x ∈ section43TimeStrictPositiveRegion k) →
      (∫ t, A.distribution (osiiPositiveRealTimeEmbed t)
        (osiiFullSourceSpatialSlice (diffVarReduction 2 k f) t)) = T f) :
    TimeEdge T A := by
  intro f K hK hs hf
  obtain ⟨η,hη,hηs,hηc⟩ :=
    exists_compact_schwartz_cutoff_eq_one_on_compact_subset_open hK
      (isOpen_section43TimeStrictPositiveRegion k) hs
  have hzero : 0 ∈ osiiStageMovingSliceCarrier A η := by
    intro t ht
    simpa using ha t (hηs ht)
  let L := (osiiStageMovingSliceDistribution A η hηc 0).comp (diffVarReduction 2 k)
  let U := (reducedTimeProjectionCLM 2 k) ⁻¹' K
  have hu : IsClosed U := hK.isClosed.preimage (reducedTimeProjectionCLM 2 k).continuous
  have hL (g : Test 2 (k+1)) (hg : tsupport ⇑g ⊆ U) :
      L g = ∫ t, A.distribution (osiiPositiveRealTimeEmbed t)
        (osiiFullSourceSpatialSlice (diffVarReduction 2 k g) t) := by
    have hw := reducedTimeCutoff_smul_diffVarReduction_eq_of_one_on_tsupport η g
      (fun _ hx => hη _ (hg hx))
    rw [show L = (osiiStageMovingSliceDistribution A η hηc 0).comp
      (diffVarReduction 2 k) from rfl,ContinuousLinearMap.comp_apply,
      osiiStageMovingSliceDistribution_apply_of_mem A η hηc 0 hzero,osiiStageMovingSliceScalar_zero,
      osiiMovingSpatialSliceIntegral]
    apply integral_congr_ae
    filter_upwards with t
    have he := slice_time_cutoff η (diffVarReduction 2 k g) t
    rw [hw] at he
    symm
    exact (congrArg (A.distribution (osiiPositiveRealTimeEmbed t)) he).trans
      ((A.distribution (osiiPositiveRealTimeEmbed t)).map_smul _ _)
  obtain ⟨φ,hφ,hzero',ht⟩ := exists_compactSupportApprox_zeroOff_npoint (d := 2) U f
    (fun x hx => image_eq_zero_of_notMem_tsupport fun hy => hx (hf x hy))
  have hφs (m : ℕ) : tsupport ⇑(φ m) ⊆ U := by
    apply closure_minimal _ hu
    exact fun x hx => by_contra fun hn => hx (hzero' m x hn)
  have heq (m : ℕ) : L (φ m) = T (φ m) :=
    (hL _ (hφs m)).trans (hc _ (hφ m) fun _ hx => hs (hφs m hx))
  rw [← hL f (fun x hx => hf x hx)]
  exact tendsto_nhds_unique ((L.continuous.tendsto f).comp ht)
    (((T.continuous.tendsto f).comp ht).congr' (Eventually.of_forall fun m => (heq m).symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
