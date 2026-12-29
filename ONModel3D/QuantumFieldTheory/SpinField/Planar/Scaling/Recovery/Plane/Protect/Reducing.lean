module

public import UniqueCFT.Entropy.Planar.Net

/-! Operators reducing a closed subspace form the commutant of its
orthogonal projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Protect

open UniqueCFT.Entropy.Planar (dual mem_dual)
open scoped Pointwise ComplexInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def reducing (K : ClosedSubmodule ℂ H) : VonNeumannAlgebra H :=
  dual {K.toSubmodule.starProjection}

private theorem mem_reducing_iff_mul (K : ClosedSubmodule ℂ H) (X : H →L[ℂ] H) :
    X ∈ reducing K ↔ K.toSubmodule.starProjection * X = X * K.toSubmodule.starProjection := by
  rw [reducing,mem_dual,Set.star_singleton,(isSelfAdjoint_starProjection K.toSubmodule).star_eq,
    Set.union_self,Set.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff,forall_eq]

theorem mem_reducing (K : ClosedSubmodule ℂ H) (X : H →L[ℂ] H) :
    X ∈ reducing K ↔ (∀ x ∈ K, X x ∈ K) ∧ (∀ x ∈ K, (star X) x ∈ K) := by
  let P := K.toSubmodule.starProjection
  have preserves {Y : H →L[ℂ] H} (hY : Y ∈ reducing K) (x : H) (hx : x ∈ K) : Y x ∈ K := by
    have he := DFunLike.congr_fun ((mem_reducing_iff_mul K Y).mp hY) x
    change P (Y x) = Y (P x) at he
    have hx' : P x = x := K.toSubmodule.starProjection_eq_self_iff.mpr hx
    rw [hx'] at he
    exact K.toSubmodule.starProjection_eq_self_iff.mp he
  constructor
  · intro h
    exact ⟨preserves h,preserves (star_mem h)⟩
  · rintro ⟨hX,hstar⟩
    apply (mem_reducing_iff_mul K X).mpr
    apply ContinuousLinearMap.ext
    intro x
    change P (X x) = X (P x)
    refine K.toSubmodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hX _ (K.toSubmodule.starProjection_apply_mem x)) ?_
    intro y hy
    rw [← map_sub,← ContinuousLinearMap.adjoint_inner_right]
    exact K.toSubmodule.starProjection_inner_eq_zero x _ (hstar y hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Protect
end
