module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.TimeSection
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.CompactTime

/-! Real-axis recovery, os/time.md (8). The time gap is positive on
the test support. Integration over the common basepoint and Fubini
in the time and spatial difference coordinates give the compact
identity. Fixed time projection then permits Schwartz exhaustion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open QFTInfra.Foundation MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
open OSReconstruction OSReconstruction.OSIIChapterV Filter
open QFTInfra.OsterwalderSchraderAxiom
open scoped Topology

variable {N : ℕ+} {k r : ℕ} {C : ℝ} {d : Kernel N} {M : MomentFamily N}
  {l : Fin (k+1) → Fin N}

namespace TimeKernel

variable {K : TimeKernel k C r}

theorem OnChart.slices (he : K.OnChart d l) (hd : ChartDensity M d)
    (F : Test 2 k) (hc : HasCompactSupport ⇑F)
    (hs : ∀ q ∈ tsupport ⇑F, section43QTime 2 k q ∈ section43TimeStrictPositiveRegion k) :
    (∫ t, K.stage.distribution (osiiPositiveRealTimeEmbed t) (osiiFullSourceSpatialSlice F t)) =
      ∫ q, (d (k+1) l (diffVarSection 2 k q) : ℂ) * F q := by
  let G := fun q => (d (k+1) l (diffVarSection 2 k q) : ℂ)
  let U := {q : Config 2 k | section43QTime 2 k q ∈ section43TimeStrictPositiveRegion k}
  have ho : IsOpen U := (isOpen_section43TimeStrictPositiveRegion k).preimage
    (section43QTimeCLM 2 k).continuous
  have hG : ContinuousOn G U :=
    Complex.continuous_ofReal.comp_continuousOn
      ((hd.continuous _ l).comp (diffVarSection 2 k).continuous.continuousOn
        fun _ hx => chart_section hx)
  let B := fun q => G q * F q
  have hi : Integrable B := SCV.integrable_continuousOn_mul_schwartz_of_supportsInOpen ho hG
    (ψ := F) ⟨hc,fun q => hs q⟩
  let e := section43NPointTimeSpatialMeasurableEquiv 2 k
  have hp : MeasurePreserving e.symm := MeasurePreserving.symm e
    (section43NPointTimeSpatialCLE_measurePreserving 2 k)
  have heq (p : (Fin k → ℝ) × Section43SpatialSpace 2 k) :
      e.symm p = (nPointTimeSpatialCLE 2 k).symm p := by
    apply (nPointTimeSpatialCLE 2 k).injective
    rw [ContinuousLinearEquiv.apply_symm_apply,← section43NPointTimeSpatialMeasurableEquiv_apply]
    exact e.apply_symm_apply _
  refine Eq.trans ?_ (hp.integral_comp' B)
  refine Eq.trans ?_ (integral_prod (fun p => B (e.symm p))
    (hp.integrable_comp_of_integrable hi)).symm
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ section43TimeStrictPositiveRegion k
  · rw [K.stage_apply ((osiiPositiveRealTimeEmbed_mem_rightHalfPlane_iff _).mpr ht)]
    apply integral_congr_ae
    filter_upwards with y
    rw [he t ht y,osiiFullSourceSpatialSlice_apply,heq]
  · have hz : osiiFullSourceSpatialSlice F t = 0 := by
      ext y
      rw [osiiFullSourceSpatialSlice_apply]
      apply image_eq_zero_of_notMem_tsupport
      intro hx
      exact ht (by simpa [section43QTime] using hs _ hx)
    rw [hz,map_zero]
    have hF (y : Section43SpatialSpace 2 k) : F (e.symm (t,y)) = 0 := by
      rw [heq,← osiiFullSourceSpatialSlice_apply,hz,zero_apply]
    simp only [B,hF,mul_zero,integral_zero]

theorem OnChart.compact (he : K.OnChart d l) (hd : ChartDensity M d) (ht : TranslationInvariant M)
    (f : Test 2 (k+1)) (hc : HasCompactSupport ⇑f)
    (hs : ∀ x ∈ tsupport ⇑f, reducedTimeProjectionCLM 2 k x ∈ section43TimeStrictPositiveRegion k) :
    (∫ t, K.stage.distribution (osiiPositiveRealTimeEmbed t)
      (osiiFullSourceSpatialSlice (diffVarReduction 2 k f) t)) = M (k+1) l f := by
  let F := diffVarReduction 2 k f
  have hf : tsupport ⇑f ⊆ chart (k+1) := fun x hx => chart_of_gaps (hs x hx)
  have hr := diffVarReduction_tsupport_subset_reducedDiff_image_tsupport_of_compact f hc
  have hFc : HasCompactSupport ⇑F :=
    (hc.image (BHW.reducedDiffMapRealCLM (k+1) 2).continuous).of_isClosed_subset
      (isClosed_tsupport _) hr
  have hFs : ∀ q ∈ tsupport ⇑F, section43QTime 2 k q ∈ section43TimeStrictPositiveRegion k := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := hr hq
    exact hs x hx
  let G (q : Config 2 k) := (d (k+1) l (diffVarSection 2 k q) : ℂ)
  have hG : (fun x => G (BHW.reducedDiffMapReal (k+1) 2 x) * f x) =
      fun x => (d (k+1) l x : ℂ) * f x := by
    funext x
    by_cases hx : x ∈ tsupport ⇑f
    · simp only [G,density_section_reduced hd ht l (hf hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨hi,hm⟩ := chart_density_test hd l f hc hf
  rw [hm,← hG]
  exact (he.slices hd F hFc hFs).trans
    (OSIIReducedForwardTubeBoundaryData.integral_reducedDiffKernel_eq_diffVarReduction f G
      (by rwa [hG])).symm

theorem OnChart.timeEdge (he : K.OnChart d l) (hd : ChartDensity M d)
    (ht : TranslationInvariant M) : TimeEdge (M (k+1) l) K.stage :=
  timeEdge_of_compact
    (fun t h => (osiiPositiveRealTimeEmbed_mem_rightHalfPlane_iff t).mpr h)
    (he.compact hd ht)

end TimeKernel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
