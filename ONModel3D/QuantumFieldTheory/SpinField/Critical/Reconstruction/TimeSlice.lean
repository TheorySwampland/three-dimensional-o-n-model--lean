module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.TimeFamily

/-! The Chapter VI pure-time realization evaluates compact ordered
moments. Fubini is applied in difference variables, where compactly
supported tests stay a positive distance from the time walls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction

open OSReconstruction MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.WickRotationReconstruction

variable {k : ℕ} {T : Test 2 k →L[ℂ] ℂ} {A : OSIITimeContinuationStage 2 k}

theorem integral_spatial_slices (H : OSIIReducedForwardTubeBoundaryData T)
    (hr : OSIIReducedForwardTubeTimeSliceRealizationData (A := A) H)
    (F : Test 2 k) (hc : HasCompactSupport ⇑F)
    (hs : ∀ q ∈ tsupport ⇑F, section43QTime 2 k q ∈ section43TimeStrictPositiveRegion k) :
    (∫ τ : Fin k → ℝ, A.distribution (osiiPositiveRealTimeEmbed τ)
      (osiiFullSourceSpatialSlice F τ)) =
    ∫ q : Config 2 k, H.kernel (fun j => wickRotatePoint (q j)) * F q := by
  let K (q : Config 2 k) := H.kernel (fun j => wickRotatePoint (q j))
  let U := {q : Config 2 k | section43QTime 2 k q ∈ section43TimeStrictPositiveRegion k}
  have ho : IsOpen U := (isOpen_section43TimeStrictPositiveRegion k).preimage
    (section43QTimeCLM 2 k).continuous
  have hK : ContinuousOn K U := H.holomorphic.continuousOn.comp
    continuous_osiiReducedWickRotateConfig.continuousOn
    (fun q hq => osiiReducedWickRotateConfig_mem_productForwardTube_of_strictPositive q hq)
  let B (q : Config 2 k) := K q * F q
  have hi : Integrable B :=
    SCV.integrable_continuousOn_mul_schwartz_of_supportsInOpen ho hK (ψ := F)
      ⟨hc,fun q => hs q⟩
  let e := section43NPointTimeSpatialMeasurableEquiv 2 k
  have hp : MeasurePreserving e.symm := MeasurePreserving.symm e
    (section43NPointTimeSpatialCLE_measurePreserving 2 k)
  have he (τ : Fin k → ℝ) (x : Section43SpatialSpace 2 k) :
      F (e.symm (τ,x)) = osiiFullSourceSpatialSlice F τ x := by
    rw [osiiFullSourceSpatialSlice_apply]
    apply congrArg F
    apply (nPointTimeSpatialCLE 2 k).injective
    rw [ContinuousLinearEquiv.apply_symm_apply,← section43NPointTimeSpatialMeasurableEquiv_apply]
    exact e.apply_symm_apply _
  change _ = ∫ q, B q
  refine Eq.trans ?_ (hp.integral_comp' B)
  refine Eq.trans ?_ (integral_prod (fun p => B (e.symm p))
    (hp.integrable_comp_of_integrable hi)).symm
  apply integral_congr_ae
  filter_upwards with τ
  by_cases ht : τ ∈ section43TimeStrictPositiveRegion k
  · have h := hr.spatialSlice τ ht 1 one_pos 0 (osiiFullSourceSpatialSlice F τ)
    rw [osiiMinkowskiTimeApproach_zero_one] at h
    refine h.symm.trans ?_
    apply integral_congr_ae
    filter_upwards with x
    have hw := wickRotate_timeSpatial_eq_pureTimeShift (d := 2) τ x
    simp only [B,K,e,hw,Complex.ofReal_one]
    rw [← he]
  · have hz : osiiFullSourceSpatialSlice F τ = 0 := by
      ext x
      rw [osiiFullSourceSpatialSlice_apply]
      apply image_eq_zero_of_notMem_tsupport
      intro hx
      exact ht (by simpa [section43QTime] using hs _ hx)
    simp only [B,he,hz,map_zero,zero_apply,mul_zero,integral_zero]

theorem TimeFamily.ordered {N : ℕ+} {M : MomentFamily N} (S : TimeFamily N)
    (hs : S.Supported) (he : S.Edges M) : (S.reduced hs).OrderedRecovery M := by
  intro k l f hc hf
  let H := (S.reduced hs).data k l
  let F := diffVarReduction 2 k f
  have ht := diffVarReduction_tsupport_subset_reducedDiff_image_tsupport_of_compact f hc
  have hFc : HasCompactSupport ⇑F :=
    (hc.image (BHW.reducedDiffMapRealCLM (k+1) 2).continuous).of_isClosed_subset
      (isClosed_tsupport _) ht
  have hFs (q : Config 2 k) (hq : q ∈ tsupport ⇑F) :
      section43QTime 2 k q ∈ section43TimeStrictPositiveRegion k := by
    obtain ⟨x,hx,rfl⟩ := ht hq
    exact positive_gaps (hf hx)
  refine (he k l |>.compact f hc hf).symm.trans ?_
  refine (integral_spatial_slices H (S.realization hs k l) F hFc hFs).trans ?_
  refine (OSIIReducedForwardTubeBoundaryData.integral_reducedDiffKernel_eq_diffVarReduction f
    (fun q => H.kernel (fun j => wickRotatePoint (q j)))
    (H.compactChronological_wickIntegral_integrable f hc
      (fun _ hx => positive_gaps (hf hx)))).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : f x = 0
  · simp [hx]
  rw [(S.reduced hs).kernel_ordered _ _ _ (hf (subset_tsupport _ hx))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
end
