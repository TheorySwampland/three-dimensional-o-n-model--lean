module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Gluing
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chamber
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVINativeLocality

/-! Labelled adaptation of OSReconstruction, Chapter VI
NativePartialBoundary (ModularPhysics contributors, Apache-2.0).
Use the spectral support of the actual word and the common glued
continuation to identify its closed-face Fourier pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open OSReconstruction MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open scoped Topology ComplexConjugate

variable {N : ℕ+} {k : ℕ} {D : Reduced N}

theorem coherent_of_ordered {M : MomentFamily N} (hos : IsOSMultiplet M)
    (he : D.OrderedRecovery M) : Coherent D :=
  coherent_of_chambers (M := M) (he.chamber hos)

def flatAnalytic (D : Reduced N) (l : Fin (k+1) → Fin N) (z : Fin (k*3) → ℂ) :=
  analyticKernel D l (BHW.reducedDiffSection (k+1) 2 (BHW.unflattenCfg k 2 z))

theorem Coherent.flat_holomorphic (h : Coherent D) (l : Fin (k+1) → Fin N) :
    DifferentiableOn ℂ (flatAnalytic D l) (osiiFlatEuclideanHolomorphicDomain 2 k) := by
  apply (h.analytic_holomorphic l).comp
    ((BHW.reducedDiffSection (k+1) 2).differentiable.comp ?_).differentiableOn
    (Set.mapsTo_preimage _ _)
  exact (flattenCLEquiv k 3).symm.differentiable

theorem data_kernel (D : Reduced N) (l : Fin (k+1) → Fin N) :
    (D.data k l).kernel = (D k l).toSpectralData.kernel :=
  OSIIReducedForwardTubeBoundaryData.congrBoundary_kernel _ _

theorem Coherent.flat_tube (h : Coherent D) (l : Fin (k+1) → Fin N)
    {z : Fin (k*3) → ℂ} (hz : z ∈ osiiReducedForwardFlatDomain 2 k) :
    flatAnalytic D l z = (D k l).toSpectralData.flatKernel z := by
  rw [flatAnalytic,h.analytic_eq_of_reduced_mem l]
  · rw [BHW.reducedDiffMap_section,data_kernel,OSIIReducedForwardTubeSpectralData.kernel,
      BHW.flatten_unflatten_cfg]
  · rw [BHW.reducedDiffMap_section]
    exact hz

def facePair (D : Reduced N) (l : Fin (k+1) → Fin N) (y : Fin (k*3) → ℝ)
    (hy : y ∈ closure (osiiReducedForwardFlatCone 2 k))
    (u : ℝ) (f : SchwartzMap (Fin (k*3) → ℝ) ℂ) : ℂ :=
  osiiCanonicalFrequencyDistribution (D k l).boundaryDistribution
    (osiiClosedConeDampedTest (osiiReducedForwardFlatCone 2 k) y hy (physicsFourierFlatCLM f) u)

theorem facePair_tendsto (D : Reduced N) (l : Fin (k+1) → Fin N) (y : Fin (k*3) → ℝ)
    (hy : y ∈ closure (osiiReducedForwardFlatCone 2 k)) (f : SchwartzMap (Fin (k*3) → ℝ) ℂ) :
    Tendsto (fun u => facePair D l y hy u f) (𝓝[>] (0 : ℝ))
      (𝓝 ((D k l).boundaryDistribution (OSReconstruction.unflattenSchwartzNPoint (d := 2) f))) := by
  simpa only [facePair,osiiCanonicalFrequencyDistribution_physicsFourierFlatCLM,
    osiiFlatReducedBoundaryDistribution,ContinuousLinearMap.comp_apply] using
    osiiClosedConeDampedTest_pairing_tendsto (osiiReducedForwardFlatCone 2 k) y hy
      _ (D k l).support (physicsFourierFlatCLM f)

theorem Coherent.facePair_integral (h : Coherent D) (l : Fin (k+1) → Fin N)
    (y : Fin (k*3) → ℝ) (hy : y ∈ closure (osiiReducedForwardFlatCone 2 k))
    (f : SchwartzMap (Fin (k*3) → ℝ) ℂ) (hc : HasCompactSupport ⇑f)
    (hm : ∀ x ∈ tsupport ⇑f,
      (fun a => (x a : ℂ) + (y a : ℂ) * Complex.I) ∈ osiiFlatEuclideanHolomorphicDomain 2 k) :
    facePair D l y hy 1 f =
      ∫ x, flatAnalytic D l (fun a => (x a : ℂ) + (y a : ℂ) * Complex.I) * f x := by
  obtain ⟨η,hη⟩ := osiiReducedForwardFlatCone_nonempty (d := 2) (m := k)
  exact osiiFourierLaplace_closedFace_eq_integral (osiiReducedForwardFlatCone 2 k)
    isOpen_osiiReducedForwardFlatCone osiiReducedForwardFlatCone_convex
    osiiReducedForwardFlatCone_isCone osiiReducedForwardFlatCone_salient
    _ (D k l).support hy hη f hc isOpen_osiiFlatEuclideanHolomorphicDomain
    (h.flat_holomorphic l).continuousOn (fun _ hz => h.flat_tube l hz) hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
