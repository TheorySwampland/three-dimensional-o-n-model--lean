module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Scalar

/-! The joint vector also has full support in the coupled representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Splitting

open UniformSpace
open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {A B : VonNeumannAlgebra H}

open UniqueCFT.Entropy.PulseWord.Algebra

variable {a b c d : H →L[ℂ] H}

open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Support

variable {T : Carrier H →L[ℂ] Carrier H} {h : Apart A B}

omit [CompleteSpace H] in
theorem commute_right {a : H →L[ℂ] H} {b : Product H →L[ℂ] Product H}
    (ht : Commute (block a b) T) : Commute b (rightOut.comp (T.comp right)) := by
  apply ContinuousLinearMap.ext
  intro x
  have he := DFunLike.congr_fun ht.eq (right x)
  rw [mul_apply_eq_comp,mul_apply_eq_comp,block_right] at he
  exact congrArg rightOut he

theorem central_copy (hΩ : ‖Ω‖ = 1)
    (ha : ∀ a ∈ A, a ∈ A.commutant → ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hb : ∀ b ∈ B, b ∈ B.commutant → ∃ c : ℂ, b = c • (1 : H →L[ℂ] H))
    (ht : T ∈ coupled h) (ht' : T ∈ (coupled h).commutant) :
    ∃ c : ℂ, ∀ y : Product H, T (right y) = c • right y := by
  have hl (a : H →L[ℂ] H) (hm : a ∈ A ∨ a ∈ A.commutant) :
      Commute (rep a 1) (rightOut.comp (T.comp right)) := by
    rcases hm with hm|hm
    · exact commute_right (a := a*1)
        (VonNeumannAlgebra.mem_commutant_iff.mp ht' _ (mem_coupled h hm (one_mem _)))
    exact commute_right (a := 0)
      (VonNeumannAlgebra.mem_commutant_iff.mp (right_dual h hm (one_mem _)) _ ht).symm
  have hr (b : H →L[ℂ] H) (hm : b ∈ B ∨ b ∈ B.commutant) :
      Commute (rep 1 b) (rightOut.comp (T.comp right)) := by
    rcases hm with hm|hm
    · exact commute_right (a := 1*b)
        (VonNeumannAlgebra.mem_commutant_iff.mp ht' _ (mem_coupled h (one_mem _) hm))
    exact commute_right (a := 0)
      (VonNeumannAlgebra.mem_commutant_iff.mp (right_dual h (one_mem _) hm) _ ht).symm
  obtain ⟨c,hc⟩ := scalar_rep hΩ ha hb _ hl hr
  refine ⟨c,fun y => ?_⟩
  rw [← keep_right ht]
  have he : rightOut (T (right y)) = c • y := DFunLike.congr_fun hc y
  rw [he,map_smul]

theorem cyclic_live (h : Apart A B) (hΩ : ‖Ω‖ = 1)
    (ha : ∀ a ∈ A, a ∈ A.commutant → ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hb : ∀ b ∈ B, b ∈ B.commutant → ∃ c : ℂ, b = c • (1 : H →L[ℂ] H))
    (hd : Cyclic (join A B).commutant Ω)
    (hc : Cyclic (coupled h).commutant (right (pair Ω Ω))) :
    Cyclic (coupled h).commutant (left Ω) := by
  let C := coupled h
  let P := projection C (left Ω)
  have hp : P ∈ C := projection_mem _ _
  obtain ⟨c,he⟩ := central_copy hΩ ha hb hp (central_live h hd)
  have heq : P = c • (1 : Carrier H →L[ℂ] Carrier H) := by
    refine hc.ext ?_ ?_ ?_
    · rwa [VonNeumannAlgebra.commutant_commutant]
    · exact (coupled h).commutant.commutant.toStarSubalgebra.smul_mem (one_mem _) _
    intro X _
    rw [he,smul_apply,one_apply_eq_self]
  have hw : P (left Ω) = left Ω := projection_fixed C _ (home C _)
  rw [heq,smul_apply,one_apply_eq_self] at hw
  have hn : Ω ≠ 0 := norm_ne_zero_iff.mp (hΩ ▸ one_ne_zero)
  have hne : left Ω ≠ 0 := fun he => hn (by rw [← left_out Ω,he,map_zero])
  have h₁ : c = 1 := smul_left_injective ℂ hne (hw.trans (one_smul ℂ (left Ω)).symm)
  intro z
  change z ∈ (orbit C.commutant (left Ω)).toSubmodule
  apply Submodule.starProjection_eq_self_iff.mp
  change P z = z
  rw [heq,h₁,one_smul,one_apply_eq_self]

end Splitting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
