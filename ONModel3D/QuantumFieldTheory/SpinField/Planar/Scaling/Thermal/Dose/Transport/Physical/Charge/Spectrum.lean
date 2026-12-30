module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The complex physical heat has an orthogonal expansion at real energies. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Selection.Threshold (Fiber level)
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {C : Conjugation H} {K m : H →L[ℂ] H}

open Module.End
open Real (exp log)

namespace Heated

variable (h : Heated M D P C K m)

private def mode (K : H →L[ℂ] H) (d : ℝ) : Submodule ℂ H :=
  eigenspace K.toLinearMap (exp (-d) : ℂ)

include h

private theorem symmetry : K.toLinearMap.IsSymmetric := by
  intro x y
  change ⟪K x,y⟫_ℂ = ⟪x,K y⟫_ℂ
  rw [← K.adjoint_inner_right,h.adjoint]

private theorem total : (⨆ d : ℝ, mode K d).topologicalClosure = ⊤ := by
  have ht : (⨆ c : ℂ, eigenspace K.toLinearMap c).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff]
    exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot h.compact h.symmetry
  refine eq_top_iff.mpr ?_
  rw [← ht]
  refine Submodule.topologicalClosure_mono (iSup_le fun c x hx => ?_)
  by_cases hz : x = 0
  · rw [hz]
    exact zero_mem _
  have hc : (c.re : ℂ) = c :=
    RCLike.conj_eq_iff_re.mp (h.symmetry.conj_eigenvalue_eq_self (hasEigenvalue_of_hasEigenvector ⟨hx,hz⟩))
  have hp := h.pos x hz
  have he : K x = c • x := mem_eigenspace_iff.mp hx
  have hi : (⟪x,x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [he,inner_smul_right,← hc,Complex.re_ofReal_mul,hi] at hp
  have hpos := pos_of_mul_pos_left hp (sq_nonneg _)
  refine Submodule.mem_iSup_of_mem (-log c.re) ?_
  rwa [mode,neg_neg,Real.exp_log hpos,hc]

private theorem orthogonal : OrthogonalFamily ℂ (fun d => mode K d) (fun d => (mode K d).subtypeₗᵢ) :=
  h.symmetry.orthogonalFamily_eigenspaces.comp (f := fun d : ℝ => (exp (-d) : ℂ))
    (fun _ _ he => neg_injective (Real.exp_injective (Complex.ofReal_injective he)))

/-- The eigenvectors at finite energy span the full complex space. -/
theorem resolve (x : H) : ∃ f : ℝ → H, (∀ d, K (f d) = (exp (-d) : ℂ) • f d) ∧ HasSum f x := by
  have : ∀ d, FiniteDimensional ℂ (mode K d) := fun d =>
    ContinuousLinearMap.finite_dimensional_eigenspace h.compact _
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos (-d)).ne')
  have hs := IsHilbertSum.mkInternal (mode K) h.orthogonal h.total.ge
  obtain ⟨w,hw⟩ := hs.surjective_isometry x
  exact ⟨fun d => (w d : H),fun d => mem_eigenspace_iff.mp (w d).property,
    hw ▸ h.orthogonal.hasSum_linearIsometry w⟩

theorem norm_sum {f : ℝ → H} (hf : ∀ d, K (f d) = (exp (-d) : ℂ) • f d) (s : Finset ℝ) :
    ‖∑ d ∈ s, f d‖ ^ 2 = ∑ d ∈ s, ‖f d‖ ^ 2 :=
  h.orthogonal.norm_sum (fun d => ⟨f d, mem_eigenspace_iff.mpr (hf d)⟩) s

end Heated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
