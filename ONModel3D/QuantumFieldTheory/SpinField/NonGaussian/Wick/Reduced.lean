module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced
import OSReconstruction.Adapter.Wightman
import OSReconstruction.Wightman.Reconstruction.WickRotation.RToESpectralSupport

/-! Recover reduced spectral data for the given joint Wightman family.
Every component word retains its own distribution in the difference variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick

open OSReconstruction QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction
open Critical.Reconstruction

variable {N : ℕ+} {W : JointDistribution 2 (Fin N)}

/-- Select one word at each order to apply the scalar Fourier convention
change. The other words play no role in the result for the chosen order. -/
private theorem exists_reduced_word (hs : JointSpectralSupport W)
    (k : ℕ) (l : Fin (k+1) → Fin N) :
    ∃ P : OSIIReducedForwardTubeBoundarySpectralData 2 k,
      ∀ f : Test 2 (k+1), W (k+1) l f = P.boundaryDistribution (diffVarReduction 2 k f) := by
  let ls := Function.update (fun (n : ℕ) (_ : Fin n) => (0 : Fin N)) (k+1) l
  have h : SpectralSupport (d := 2) (fun n => W n (ls n)) := by
    intro n
    obtain ⟨w, hr, hc⟩ := hs n (ls (n+1))
    exact ⟨w, w.continuous, ⟨w.map_add, w.map_smul⟩, hr, hc⟩
  obtain ⟨w, hc, hl, hr, hcone⟩ := (spectral_iff _).mp h k
  have he : ls (k+1) = l := Function.update_self _ _ _
  simp only [he] at hr
  let T : Test 2 k →L[ℂ] ℂ := ⟨hl.mk' _, hc⟩
  exact ⟨⟨T, rToE_canonicalFrequency_support_of_reduced_spectrum T hcone⟩, hr⟩

/-- Passage to difference coordinates leaves all Wightman distributions
unchanged, including the normalized empty word. -/
theorem exists_reduced (hW : IsWightmanMultiplet W) :
    ∃ D : Reduced N, D.full = W := by
  choose D hD using exists_reduced_word hW.spectral
  refine ⟨D, ?_⟩
  funext n l
  apply ContinuousLinearMap.ext
  intro f
  cases n with
  | zero => exact (hW.normalized l f).symm
  | succ k => exact (hD k l f).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick
end
