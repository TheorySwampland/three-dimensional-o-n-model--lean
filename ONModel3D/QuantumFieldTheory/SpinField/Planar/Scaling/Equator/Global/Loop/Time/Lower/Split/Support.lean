module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Split.Orbit

/-! Support of the product vector and centrality of the joint support. -/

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

theorem orbit_le_of_mem {y : H} (hy : y ∈ orbit A Ω) : orbit A y ≤ orbit A Ω := by
  intro z hz
  refine closure_minimal ?_ (orbit A Ω).isClosed hz
  rintro _ ⟨a,rfl⟩
  exact invariant A Ω a.property hy

theorem central_of_invariant (h : ∀ X ∈ A, X Ω ∈ orbit A.commutant Ω) :
    projection A Ω ∈ A.commutant := by
  apply (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection
    A.commutant).mpr
  rw [VonNeumannAlgebra.commutant_commutant]
  intro X hX
  rw [Module.End.mem_invtSubmodule,Submodule.range_starProjection]
  intro z hz
  refine closure_minimal ?_ ((orbit A.commutant Ω).isClosed.preimage X.continuous) hz
  rintro _ ⟨a,rfl⟩
  change X (a.val Ω) ∈ orbit A.commutant Ω
  rw [← mul_apply_eq_comp,VonNeumannAlgebra.mem_commutant_iff.mp a.property _ hX,
    mul_apply_eq_comp]
  exact invariant _ _ a.property (h _ hX)

theorem central_live (h : Apart A B) (hd : Cyclic (join A B).commutant Ω) :
    projection (coupled h) (left Ω) ∈ (coupled h).commutant := by
  apply central_of_invariant
  intro T ht
  rw [← keep_left ht Ω]
  exact dual_live h hd _

theorem cyclic_copy (h : Apart A B) (hΩ : ‖Ω‖ = 1) (hi : FiniteInfo Ω A B)
    (hd : Cyclic (join A B).commutant Ω) :
    Cyclic (coupled h).commutant (right (pair Ω Ω)) := by
  let C := coupled h
  let v := right (pair Ω Ω)
  have hp : IsStarProjection (projection C v) := isStarProjection_starProjection
  have hz : (1 - projection C v) v = 0 := by
    rw [sub_apply,one_apply_eq_self,projection_fixed _ _ (home C v),sub_self]
  have hx := singular_zero (h := h) (sub_mem (one_mem C) (projection_mem C v))
    hp.one_sub hΩ hi hz
  rw [sub_apply,one_apply_eq_self,sub_eq_zero] at hx
  have hu : left Ω ∈ orbit C.commutant v :=
    Submodule.starProjection_eq_self_iff.mp hx.symm
  intro z
  change z ∈ orbit C.commutant v
  rw [resolve z]
  exact (orbit C.commutant v).add_mem
    (orbit_le_of_mem hu (dual_live h hd z.fst)) (dual_copy h hd z.snd)

end Splitting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
