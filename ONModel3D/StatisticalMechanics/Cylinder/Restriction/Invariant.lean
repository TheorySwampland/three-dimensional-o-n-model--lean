module

public import ONModel3D.StatisticalMechanics.Cylinder.Restriction.Commutant
import Mathlib.Tactic

/-! Invariant subspaces of the restricted type have equivariant
orthogonal projections. Commutativity then forces every stabilizer
intertwiner to preserve each such subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction

open scoped InnerProductSpace

variable {N d : ℕ+} {R : Action N d}
  {A B C D : Module.End ℂ (Carrier d)}
variable {S T : Submodule ℂ (Carrier d)}

def Invariant (R : Action N d) (S : Submodule ℂ (Carrier d)) : Prop :=
  ∀ u : H N, ∀ x ∈ S, R u.val x ∈ S

theorem inner_map (hR : IsType R) (g : GroupO N) (x y : Carrier d) :
    ⟪R g x, R g y⟫_ℂ = ⟪x,y⟫_ℂ :=
  (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (R g)).mp (hR.2.2 g) x y

theorem inv_apply (R : Action N d) (g : GroupO N) (x : Carrier d) :
    R g (R g⁻¹ x) = x := by
  rw [← mul_apply_eq_comp, ← map_mul R, mul_inv_cancel, map_one R]
  rfl

theorem Invariant.orthogonal (hR : IsType R) (h : Invariant R S) : Invariant R Sᗮ := by
  intro u x hx
  refine (S.mem_orthogonal _).mpr fun y hy => ?_
  have he := inner_map hR u.val (R u.val⁻¹ y) x
  rw [inv_apply] at he
  exact he.trans ((S.mem_orthogonal _).mp hx _ (h u⁻¹ y hy))

theorem Invariant.central (hR : IsType R) (h : Invariant R S) :
    Central R S.starProjection.toLinearMap := by
  intro u
  refine LinearMap.ext fun x => ?_
  change S.starProjection (R u.val x) = R u.val (S.starProjection x)
  refine Submodule.eq_starProjection_of_mem_orthogonal (h u _ (by simp)) ?_
  rw [← map_sub]
  exact h.orthogonal hR u _ (S.sub_starProjection_mem_orthogonal _)

theorem Invariant.preserved (hR : IsType R) (h : Invariant R S) (ha : Central R A)
    {x : Carrier d} (hx : x ∈ S) : A x ∈ S := by
  have he : S.starProjection (A x) = A (S.starProjection x) :=
    LinearMap.congr_fun ((h.central hR).commute hR ha) x
  rw [Submodule.starProjection_eq_self_iff.mpr hx] at he
  exact Submodule.starProjection_eq_self_iff.mp he

theorem Invariant.project (hR : IsType R) (h : Invariant R S) (ht : Invariant R T)
    {x : Carrier d} (hx : x ∈ S) : T.starProjection x ∈ S :=
  h.preserved hR (ht.central hR) hx

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction
end
