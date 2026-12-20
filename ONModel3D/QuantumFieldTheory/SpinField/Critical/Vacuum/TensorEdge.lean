module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.WardTrace

/-! From compact temporal tensors to all tests supported over a compact
set of positive time gaps. Use OSReconstruction's Chapter V moving
spatial slice theorem with the actual reduced labelled functional.
Only inclusion of the positive real chamber in the time carrier is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open OSReconstruction OSReconstruction.OSIIChapterV OSReconstruction.OSIIChapterVI
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open MeasureTheory Filter QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open scoped Topology Distributions Matrix.Norms.Operator LineDeriv

variable {N : ℕ+} {k : ℕ} {M : MomentFamily N} {A : OSIITimeContinuationStage 2 k}

def TensorEdge (T : Test 2 k →L[ℂ] ℂ) (A : OSIITimeContinuationStage 2 k) : Prop :=
  ∀ (φ : SchwartzMap (Fin k → ℝ) ℂ) (χ : SchwartzMap (Section43SpatialSpace 2 k) ℂ),
    SCV.SupportsInOpen ⇑φ (section43TimeStrictPositiveRegion k) →
    T (section43NPointTimeSpatialTensor 2 k φ χ) =
      ∫ t, A.distribution (osiiPositiveRealTimeEmbed t) χ * φ t

variable {T : Test 2 k →L[ℂ] ℂ} {l : Fin (k+1) → Fin N}

theorem TensorEdge.represents (he : TensorEdge T A)
    {U : Set (Fin k → ℝ)} (hU : U ⊆ section43TimeStrictPositiveRegion k) :
    OSIITimeSpatialRepresentsDistributionOn (orderedTransportDistribution T)
      (fun t => A.distribution (osiiPositiveRealTimeEmbed t)) U := by
  intro χ φ hφ
  rw [ContinuousLinearMap.comp_apply,orderedTransportDistribution_orderedPullbackTimeSpatialTensor,
    section43TimeSpatialTensorCLM_apply]
  exact he φ χ ⟨hφ.1,hφ.2.trans hU⟩

theorem slice_time_cutoff (η : SchwartzMap (Fin k → ℝ) ℂ) (F : Test 2 k) (t : Fin k → ℝ) :
    osiiFullSourceSpatialSlice
      (SchwartzMap.smulLeftCLM ℂ (section43NPointTimeCutoffWeight 2 k η) F) t =
      η t • osiiFullSourceSpatialSlice F t := by
  ext q
  rw [osiiFullSourceSpatialSlice_apply,SchwartzMap.smulLeftCLM_apply_apply
    (section43NPointTimeCutoffWeight_hasTemperateGrowth 2 k η),smul_apply,smul_eq_mul,
    osiiFullSourceSpatialSlice_apply]
  simp [section43NPointTimeCutoffWeight,section43QTime]

theorem TensorEdge.cutoff (he : TensorEdge T A)
    (ha : ∀ t ∈ section43TimeStrictPositiveRegion k, osiiPositiveRealTimeEmbed t ∈ A.carrier)
    (η : SchwartzMap (Fin k → ℝ) ℂ) (hc : HasCompactSupport ⇑η)
    (hs : tsupport ⇑η ⊆ section43TimeStrictPositiveRegion k) (F : Test 2 k) :
    (∫ t, η t * A.distribution (osiiPositiveRealTimeEmbed t) (osiiFullSourceSpatialSlice F t)) =
      T (SchwartzMap.smulLeftCLM ℂ (section43NPointTimeCutoffWeight 2 k η) F) := by
  have hcont (χ : SchwartzMap (Section43SpatialSpace 2 k) ℂ) :
      ContinuousOn (fun t => A.distribution (osiiPositiveRealTimeEmbed t) χ) (tsupport ⇑η) :=
    (A.weaklyHolomorphic χ).continuousOn.comp continuous_osiiPositiveRealTimeEmbed.continuousOn
      fun t ht => ha t (hs ht)
  rw [← orderedTransportDistribution_cutoff]
  exact osiiMovingSpatialSliceIntegral_eq_orderedPullbackFullCutoff
    (orderedTransportDistribution T) η (fun t => A.distribution (osiiPositiveRealTimeEmbed t))
    (tsupport ⇑η) hc Set.Subset.rfl hcont
    (fun χ => hc.isCompact.exists_bound_of_continuousOn (hcont χ)) (he.represents hs) F

theorem TensorEdge.timeEdge (he : TensorEdge (reducedMoment M l) A)
    (hos : IsOSMultiplet M)
    (ha : ∀ t ∈ section43TimeStrictPositiveRegion k, osiiPositiveRealTimeEmbed t ∈ A.carrier) :
    TimeEdge (M (k+1) l) A := by
  intro f K hK hs hf
  obtain ⟨η,hη,hηs,hηc⟩ :=
    exists_compact_schwartz_cutoff_eq_one_on_compact_subset_open hK
      (isOpen_section43TimeStrictPositiveRegion k) hs
  have hw := reducedTimeCutoff_smul_diffVarReduction_eq_of_one_on_tsupport η f
    (fun x hx => hη _ (hf x hx))
  have h := he.cutoff ha η hηc hηs (diffVarReduction 2 k f)
  rw [hw,← reducedMoment_factors hos l] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with t
  have hslice := slice_time_cutoff η (diffVarReduction 2 k f) t
  rw [hw] at hslice
  exact (congrArg (A.distribution (osiiPositiveRealTimeEmbed t)) hslice).trans
    ((A.distribution (osiiPositiveRealTimeEmbed t)).map_smul _ _)

theorem tensorEdge_iff (hos : IsOSMultiplet M)
    (ha : ∀ t ∈ section43TimeStrictPositiveRegion k, osiiPositiveRealTimeEmbed t ∈ A.carrier) :
    TensorEdge (reducedMoment M l) A ↔ TimeEdge (M (k+1) l) A :=
  ⟨fun he => he.timeEdge hos ha,fun he => edge_tensor he⟩

theorem tensorEdge_iff_of_growth (hos : IsOSMultiplet M)
    (G : OSIIFullTimeStageVladimirovGrowthData A) :
    TensorEdge (reducedMoment M l) A ↔ TimeEdge (M (k+1) l) A :=
  tensorEdge_iff hos (timeStage_positive G)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
