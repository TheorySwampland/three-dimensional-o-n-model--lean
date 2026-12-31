module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic

/-! A bound on the quadratic variational problem gives an actual flow.
The representing vector belongs to the gradient range, so it can itself
be used in the variational inequality. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spread

open scoped InnerProductSpace
open Finset

variable {X E : Type} [Fintype X] [Fintype E] {K : ℝ}

private theorem realize (D : (X → ℝ) →ₗ[ℝ] (E → ℝ)) (A : (X → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ F, 2 * A F - (∑ e, D F e ^ 2) ≤ K) :
    ∃ g : E → ℝ, (∑ e, g e ^ 2) ≤ K ∧ ∀ F, (∑ e, g e * D F e) = A F := by
  let M := (WithLp.linearEquiv 2 ℝ (E → ℝ)).symm.toLinearMap ∘ₗ D
  have hk : M.rangeRestrict.ker ≤ A.ker := by
    rw [LinearMap.ker_rangeRestrict]
    intro F hF
    have hf : D F = 0 := by
      apply (WithLp.linearEquiv 2 ℝ (E → ℝ)).symm.injective
      rw [map_zero]
      exact LinearMap.mem_ker.mp hF
    rw [LinearMap.mem_ker]
    by_contra hn
    have he := h (((K+1) / (2 * A F)) • F)
    simp only [map_smul,hf,smul_zero,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero,
      sub_zero,smul_eq_mul] at he
    have hc : 2 * ((K+1) / (2 * A F) * A F) = K+1 := by field_simp
    linarith
  let L : M.range →ₗ[ℝ] ℝ := LinearMap.liftOfSurjective M.surjective_rangeRestrict ⟨A,hk⟩
  let z := (InnerProductSpace.toDual ℝ M.range).symm (LinearMap.toContinuousLinearMap L)
  have hp (F : X → ℝ) : ⟪z,M.rangeRestrict F⟫_ℝ = A F := by
    unfold z
    rw [InnerProductSpace.toDual_symm_apply]
    exact LinearMap.equivOfSurjective_apply M.surjective_rangeRestrict hk
  obtain ⟨f,hf⟩ := M.surjective_rangeRestrict z
  have he (F : X → ℝ) : (∑ e, D f e * D F e) = A F := by
    rw [← hp,← hf,Submodule.coe_inner,real_inner_comm,
      EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    rfl
  refine ⟨D f,?_,he⟩
  have ht := h f
  rw [← he] at ht
  simp only [← sq] at ht
  linarith

theorem edge_flow (S : Finset X) (a b : E → X)
    (h : ∀ F : X → ℝ, 2 * (∑ x ∈ S, (F x - (∑ y, F y) / Fintype.card X)) -
      (∑ e, (F (a e) - F (b e)) ^ 2) ≤ K) :
    ∃ g : E → ℝ, (∑ e, g e ^ 2) ≤ K ∧ ∀ F : X → ℝ,
      (∑ e, g e * (F (a e) - F (b e))) =
        (∑ x ∈ S, F x) - S.card * ((∑ y, F y) / Fintype.card X) := by
  let D : (X → ℝ) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun F e => F (a e) - F (b e)
      map_add' := by intro F G; ext e; simp only [Pi.add_apply]; ring
      map_smul' := by intro t F; ext e; simp [mul_sub] }
  let A : (X → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun F => (∑ x ∈ S, F x) - S.card * ((∑ y, F y) / Fintype.card X)
      map_add' := by
        intro F G
        simp only [Pi.add_apply,sum_add_distrib]
        ring
      map_smul' := by
        intro t F
        simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,RingHom.id_apply]
        ring }
  refine realize D A fun F => ?_
  have hh := h F
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hh
  exact hh

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spread
