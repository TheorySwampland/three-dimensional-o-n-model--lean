module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.OrderedKernel

/-! The positive real edge of an ordered time stage for one word.
Compactness concerns only the time gaps, so the same statement applies
to the spatial Schwartz tests used in the Ward identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction

open OSReconstruction MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom

variable {k : ℕ}

def TimeEdge (T : Test 2 (k+1) →L[ℂ] ℂ) (A : OSIITimeContinuationStage 2 k) : Prop :=
  ∀ (f : Test 2 (k+1)) (K : Set (Fin k → ℝ)), IsCompact K →
    K ⊆ section43TimeStrictPositiveRegion k →
    (∀ x ∈ tsupport ⇑f, OSIIChapterV.reducedTimeProjectionCLM 2 k x ∈ K) →
    (∫ τ : Fin k → ℝ, A.distribution (osiiPositiveRealTimeEmbed τ)
      (osiiFullSourceSpatialSlice (diffVarReduction 2 k f) τ)) = T f

theorem positive_gaps {x : Config 2 (k+1)} (hx : x ∈ orderedPositiveTimeRegion 2 (k+1)) :
    OSIIChapterV.reducedTimeProjectionCLM 2 k x ∈ section43TimeStrictPositiveRegion k := by
  intro i
  change 0 < x i.succ 0 - x i.castSucc 0
  exact sub_pos.mpr ((hx _).2 _ i.castSucc_lt_succ)

theorem TimeEdge.compact {T : Test 2 (k+1) →L[ℂ] ℂ} {A : OSIITimeContinuationStage 2 k}
    (he : TimeEdge T A) (f : Test 2 (k+1)) (hc : HasCompactSupport ⇑f)
    (hs : tsupport ⇑f ⊆ orderedPositiveTimeRegion 2 (k+1)) :
    (∫ τ : Fin k → ℝ, A.distribution (osiiPositiveRealTimeEmbed τ)
      (osiiFullSourceSpatialSlice (diffVarReduction 2 k f) τ)) = T f :=
  he f _ (hc.image (OSIIChapterV.reducedTimeProjectionCLM 2 k).continuous)
    (by rintro _ ⟨x,hx,rfl⟩; exact positive_gaps (hs hx)) (fun x hx => ⟨x,hx,rfl⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
end
