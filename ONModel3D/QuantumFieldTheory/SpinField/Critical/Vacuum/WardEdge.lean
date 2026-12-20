module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.EuclideanWard

/-! Adapted from OSReconstruction, Chapter VI EuclideanWardTimeEdge
(ModularPhysics contributors, Apache-2.0). The original label word is
fixed throughout the Euclidean Ward identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open OSReconstruction OSReconstruction.OSIIChapterV OSReconstruction.OSIIChapterVI
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open MeasureTheory Filter QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open scoped Topology Distributions Matrix.Norms.Operator LineDeriv

variable {N : ℕ+} {k : ℕ} {M : MomentFamily N} {A : OSIITimeContinuationStage 2 k}

variable {l : Fin (k+1) → Fin N}

theorem edge_tensor (he : TimeEdge (M (k+1) l) A)
    (φ : SchwartzMap (Fin k → ℝ) ℂ) (χ : SchwartzMap (Section43SpatialSpace 2 k) ℂ)
    (hs : SCV.SupportsInOpen ⇑φ (section43TimeStrictPositiveRegion k)) :
    reducedMoment M l (section43NPointTimeSpatialTensor 2 k φ χ) =
      ∫ t, A.distribution (osiiPositiveRealTimeEmbed t) χ * φ t := by
  let c := BHW.normalizedCutoffOfBump 2
  let u := section43NPointTimeSpatialTensor 2 k φ χ
  have h := he (BHW.reducedTestLift k 2 c.toSchwartz u) (tsupport ⇑φ) hs.1.isCompact hs.2
    (fun _ hx => tsupport_section43NPointTimeSpatialTensor_subset_time_preimage 2 k φ χ
      (reducedTestLift_tsupport_subset_reducedDiff_preimage_tsupport c.toSchwartz u hx))
  rw [diffVarReduction_reducedTestLift] at h
  refine h.symm.trans ?_
  apply integral_congr_ae
  filter_upwards with t
  rw [show u = section43NPointTimeSpatialTensor 2 k φ χ from rfl,
    osiiFullSourceSpatialSlice_timeSpatialTensor,map_smul,smul_eq_mul,mul_comm]

theorem edge_ward (hos : IsOSMultiplet M) (he : TimeEdge (M (k+1) l) A)
    (a : Fin 2) (φ : SchwartzMap (Fin k → ℝ) ℂ)
    (χ : SchwartzMap (Section43SpatialSpace 2 k) ℂ)
    (hφ : SCV.SupportsInOpen ⇑φ (section43TimeStrictPositiveRegion k)) :
    (∑ j : Fin k,
      ((∫ t, A.distribution (osiiPositiveRealTimeEmbed t)
          (spatialCoordinateMultiplier j a χ) *
          (∂_{(Pi.single j (1 : ℝ) : Fin k → ℝ)} φ) t) -
       (∫ t, A.distribution (osiiPositiveRealTimeEmbed t)
          (∂_{EuclideanSpace.single (j,a) (1 : ℝ)} χ) * timeCoordinateMultiplier j φ t))) = 0 := by
  have hs (ψ : SchwartzMap (Fin k → ℝ) ℂ) (h : tsupport ⇑ψ ⊆ tsupport ⇑φ) :
      SCV.SupportsInOpen ⇑ψ (section43TimeStrictPositiveRegion k) :=
    ⟨hφ.1.isCompact.of_isClosed_subset (isClosed_tsupport _) h,h.trans hφ.2⟩
  have h := reducedMoment_ward hos l _ (osiiEuclideanTimeSpaceGenerator_skew a)
    (section43NPointTimeSpatialTensor 2 k φ χ)
  rw [euclideanWard_timeSpatialTensor,map_sum] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro j _
  rw [map_sub,edge_tensor he _ _ (hs _ (SchwartzMap.tsupport_lineDerivOp_subset _ _)),
    edge_tensor he _ _ (hs (timeCoordinateMultiplier j φ)
      ((SchwartzMap.tsupport_smulLeftCLM_subset (fun t : Fin k → ℝ => (t j : ℂ)) φ).trans
        Set.inter_subset_left))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
