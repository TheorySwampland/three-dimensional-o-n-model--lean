module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.HalfTranslation
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVINativeSpectralCondition
import OSReconstruction.Adapter.Wightman

/-! The mixed family in consecutive difference coordinates. The
spectral conversion follows the positive Fourier rescaling in
OSReconstruction's Chapter VI NativeSpectralCondition (ModularPhysics
Contributors, Apache-2.0), with the supported distribution allowed to
depend on the entire ordered word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction

open OSReconstruction QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction

/-- A word of length k+1 has k successive differences. -/
abbrev Reduced (N : ℕ+) :=
  (k : ℕ) → (Fin (k+1) → Fin N) → OSIIReducedForwardTubeBoundarySpectralData 2 k

namespace Reduced

variable {N : ℕ+} (D : Reduced N)

/-- Recover the original spacetime variables by integrating out the
basepoint. Only the empty word is supplied by normalization. -/
def full : JointDistribution 2 (Fin N)
  | 0, _ => zeroGapNPointEvalCLM 2
  | k+1, l => (D k l).boundaryDistribution.comp (diffVarReduction 2 k)

theorem normalized (l : Fin 0 → Fin N) (f : Test 2 0) : D.full 0 l f = f 0 := rfl

theorem full_succ (k : ℕ) (l : Fin (k+1) → Fin N) (f : Test 2 (k+1)) :
    D.full (k+1) l f = (D k l).boundaryDistribution (diffVarReduction 2 k f) := rfl

theorem translation : TranslationInvariant D.full := by
  intro n l a f g hfg
  cases n with
  | zero =>
    rw [D.normalized,D.normalized,hfg]
    exact congrArg f (Subsingleton.elim _ _)
  | succ k =>
    let u : Config 2 (k+1) := fun _ => a
    have hg : g = translateSchwartzConfiguration u f := SchwartzMap.ext hfg
    have hu : OSIIChapterV.reducedConfigurationDisplacement u = 0 := by
      ext i j
      simp [OSIIChapterV.reducedConfigurationDisplacement_apply,u]
    rw [D.full_succ,D.full_succ,hg,OSIIChapterV.diffVarReduction_translateSchwartzConfiguration,hu]
    congr 1
    ext
    simp

theorem frequency_zero {k : ℕ} (P : OSIIReducedForwardTubeBoundarySpectralData 2 k)
    (φ : SchwartzNPointSpace 2 k)
    (hφ : ∀ q, φ q ≠ 0 → ∃ j, q j ∉ ForwardMomentumCone 2) :
    P.boundaryDistribution (SchwartzNPointSpace.fourierTransform 2 φ) = 0 := by
  let ψ := physicsFourierFlatCLM (OSReconstruction.flattenSchwartzNPoint (d := 2) φ.fourierTransform)
  rw [← P.toSpectralData_reducedBoundaryDistribution]
  change osiiCanonicalFrequencyDistribution P.boundaryDistribution ψ = 0
  apply (hasFourierSupportInDualCone_osiiReducedForwardFlatCone_iff _).mp P.support
  intro p hp hcone
  let c := 1 / (2 * Real.pi)
  let q := fun j => c • osiiCanonicalFrequencyParticleBlock 2 k p j
  have hq : φ q ≠ 0 := by
    change physicsFourierFlatCLM
      (OSReconstruction.flattenSchwartzNPoint (d := 2) φ.fourierTransform) p ≠ 0 at hp
    rw [physicsFourierFlatCLM_flattenSchwartzNPoint_fourierTransform] at hp
    exact hp
  obtain ⟨j,hj⟩ := hφ q hq
  apply hj
  rw [mem_forwardMomentumCone_iff_forall_openForward_pairing_nonneg]
  intro y hy
  have hpos := (mem_forwardMomentumCone_iff_forall_openForward_pairing_nonneg _).mp (hcone j) y hy
  have hs : euclideanDot y (q j) = c * euclideanDot y (osiiCanonicalFrequencyParticleBlock 2 k p j) := by
    simp only [euclideanDot,q,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]
  rw [hs]
  exact mul_nonneg (by unfold c; positivity) hpos

/-- On each arbitrary choice of a word at each length, the native
Fourier condition converts to the public basepoint convention. -/
theorem spectral_choice (l : (n : ℕ) → Fin n → Fin N) :
    SpectralSupport (d := 2) (fun n => D.full n (l n)) := by
  apply (spectral_iff _).mpr
  intro k
  let P := D k (l (k+1))
  let w := P.boundaryDistribution
  exact ⟨w,w.continuous,⟨w.map_add,w.map_smul⟩,fun _ => rfl,frequency_zero P⟩

theorem spectral : JointSpectralSupport D.full := by
  intro k l
  let ls := Function.update (fun (n : ℕ) (_ : Fin n) => (0 : Fin N)) (k+1) l
  obtain ⟨w,hc,hl,hr,hs⟩ := D.spectral_choice ls k
  have he : ls (k+1) = l := Function.update_self _ _ _
  simp only [he] at hr
  let T : Test 2 k →L[ℂ] ℂ :=
    { toFun := w
      map_add' := hl.map_add
      map_smul' := hl.map_smul
      cont := hc }
  exact ⟨T,hr,hs⟩

end Reduced
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
end
