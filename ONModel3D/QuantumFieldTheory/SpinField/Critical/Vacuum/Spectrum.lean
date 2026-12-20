module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.BoostSlice
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.TimeFamily

/-! Adapted from OSReconstruction, Chapter VI CanonicalBoundaryWard
and CanonicalSpectrum (ModularPhysics contributors, Apache-2.0).
Lorentz transport and temporal vanishing refer to the particular
tempered boundary produced by each word's time stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open OSReconstruction OSReconstruction.OSIIChapterV OSReconstruction.OSIIChapterVI
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open MeasureTheory Filter QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open scoped Topology Distributions Matrix.Norms.Operator LineDeriv

variable {N : ℕ+} {k : ℕ} {M : MomentFamily N} {A : OSIITimeContinuationStage 2 k}

theorem TimeWard.boost (hw : TimeWard A) (G : OSIIFullTimeStageVladimirovGrowthData A)
    (B : OSIIFullTimeStageTemperedBoundaryData A) (a : Fin 2) (t : ℝ)
    (Φ : SchwartzMap (Section43TimeSpatialSpace 2 k) ℂ) :
    B.timeSpatialBoundary
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (osiiCoupledBoostCLE 2 k a t) Φ) =
      B.timeSpatialBoundary Φ :=
  osiiCoupledBoost_pairing_eq a _
    (boost_generator_zero G B hw a (fun _ => 1) (by intro; norm_num)) t Φ

theorem TimeWard.reduced_boost (hw : TimeWard A) (G : OSIIFullTimeStageVladimirovGrowthData A)
    (B : OSIIFullTimeStageTemperedBoundaryData A) (a : Fin 2) (t : ℝ) (f : Test 2 k) :
    B.reducedBoundary
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (osiiNPointBoostCLE 2 k a t) f) =
      B.reducedBoundary f := by
  let C := nPointTimeSpatialSchwartzCLE (d := 2) (n := k)
  have h := hw.boost G B a t (C f)
  change B.reducedBoundary
      (C.symm (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (osiiCoupledBoostCLE 2 k a t) (C f))) =
    B.reducedBoundary (C.symm (C f)) at h
  rw [show SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (osiiCoupledBoostCLE 2 k a t) (C f) =
        C (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (osiiNPointBoostCLE 2 k a t) f)
    from (nPointTimeSpatialSchwartzCLE_boost a t f).symm,C.symm_apply_apply,C.symm_apply_apply] at h
  exact h

theorem TimeWard.lorentz_transport (hw : TimeWard A)
    (G : OSIIFullTimeStageVladimirovGrowthData A) (B : OSIIFullTimeStageTemperedBoundaryData A) :
    OSIICanonicalFrequencyLorentzTransport 2 k
      (osiiCanonicalFrequencyDistribution B.reducedBoundary) :=
  osiiCanonicalFrequencyLorentzTransport_of_boosts _ fun a =>
    osiiCanonicalFrequencyDistribution_boost_eq a _ (hw.reduced_boost G B a)

theorem temporal_vanishing (G : OSIIFullTimeStageVladimirovGrowthData A) :
    Distribution.IsVanishingOn
      (osiiCanonicalFrequencyDistribution G.toTemperedBoundaryDataAllArity.reducedBoundary)
      (osiiCanonicalFrequencyTemporalCylinder 2 k)ᶜ := by
  cases k with
  | zero =>
    intro φ hφ
    have hz : φ = 0 := by
      ext p
      by_contra hp
      exact hφ (subset_tsupport _ (Function.mem_support.mpr hp))
        ((mem_osiiCanonicalFrequencyTemporalCylinder_iff p).mpr fun j => Fin.elim0 j)
    rw [hz,map_zero]
  | succ k =>
    exact G.osiiCanonicalFrequencyDistribution_isVanishingOn_compl_temporalCylinder

theorem support_of_timeEdge {l : Fin (k+1) → Fin N}
    (G : OSIIFullTimeStageVladimirovGrowthData A)
    (hos : IsOSMultiplet M) (he : TimeEdge (M (k+1) l) A) :
    HasFourierSupportInDualCone (osiiReducedForwardFlatCone 2 k)
      (osiiCanonicalFrequencyDistribution G.toTemperedBoundaryDataAllArity.reducedBoundary) :=
  osiiCanonicalFrequency_support_of_temporalVanishing_of_lorentzTransport _
    (temporal_vanishing G)
    ((timeWard_of_edge G hos he).lorentz_transport G G.toTemperedBoundaryDataAllArity)

theorem timeFamily_supported {P : TimeFamily N}
    (hos : IsOSMultiplet M) (he : P.Edges M) : P.Supported :=
  fun k l => support_of_timeEdge (P.bound k l) hos (he k l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
