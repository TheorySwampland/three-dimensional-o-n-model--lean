module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Family
public import Mathlib.Algebra.Star.StarProjection

/-! Commuting actions on the joint and independent summands. -/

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

theorem mem_dual (h : Apart A B) {T : Carrier H →L[ℂ] Carrier H}
    (ht : ∀ a ∈ A, ∀ b ∈ B, Commute (tag a b) T) :
    T ∈ (coupled h).commutant := by
  rw [← SetLike.mem_coe,VonNeumannAlgebra.coe_commutant,coupled_set]
  apply Set.subset_centralizer_centralizer
  rintro _ ⟨ι,hι,u,v,hu,hv,rfl⟩
  rw [Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => ht _ (hu i) _ (hv i)

theorem left_dual (h : Apart A B) {x : H →L[ℂ] H} (hx : x ∈ (join A B).commutant) :
    block x 0 ∈ (coupled h).commutant := by
  apply mem_dual
  intro a ha b hb
  have he := VonNeumannAlgebra.mem_commutant_iff.mp hx _
    (mul_mem (le_join_left A B ha) (le_join_right A B hb))
  rw [Commute,SemiconjBy,tag,block_mul,block_mul,he,mul_zero,zero_mul]

theorem right_dual (h : Apart A B) (ha : a ∈ A.commutant) (hb : b ∈ B.commutant) :
    block 0 (rep a b) ∈ (coupled h).commutant := by
  apply mem_dual
  intro c hc d hd
  rw [Commute,SemiconjBy,tag,block_mul,block_mul,mul_zero,zero_mul,rep_mul,rep_mul,
    VonNeumannAlgebra.mem_commutant_iff.mp ha _ hc,
    VonNeumannAlgebra.mem_commutant_iff.mp hb _ hd]

theorem live_mem (h : Apart A B) : live H ∈ (coupled h).commutant :=
  left_dual h (one_mem _)

theorem copy_mem (h : Apart A B) : copy H ∈ (coupled h).commutant := by
  rw [copy,← rep_one]
  exact right_dual h (one_mem _) (one_mem _)

theorem live_proj : IsStarProjection (live H) := by
  constructor
  · rw [IsIdempotentElem,live,block_mul,one_mul,zero_mul]
  · apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
      WithLp.prod_inner_apply,WithLp.prod_inner_apply]
    change inner ℂ x.fst y.fst + inner ℂ x.snd 0 = inner ℂ x.fst y.fst + inner ℂ 0 y.snd
    rw [inner_zero_left,inner_zero_right]

theorem copy_proj : IsStarProjection (copy H) := by
  constructor
  · rw [IsIdempotentElem,copy,block_mul,one_mul,zero_mul]
  · apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
      WithLp.prod_inner_apply,WithLp.prod_inner_apply]
    change inner ℂ x.fst 0 + inner ℂ x.snd y.snd = inner ℂ 0 y.fst + inner ℂ x.snd y.snd
    rw [inner_zero_left,inner_zero_right]

end Splitting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
