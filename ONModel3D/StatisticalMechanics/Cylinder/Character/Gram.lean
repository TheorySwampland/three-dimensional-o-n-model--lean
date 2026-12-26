module

public import ONModel3D.StatisticalMechanics.Cylinder.Character.Joint
import Mathlib.Tactic

/-! Pulling an invariant Hilbert inner product back along any
intertwiner gives a symmetric member of the stabilizer commutant.
These operators therefore admit one common orthonormal eigenbasis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

open Restriction
variable {N d : ℕ+} {R : Action N d}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  {U : Representation ℂ (H N) W}

def gram (F : IntertwiningMap (restrict R) U) : Module.End ℂ (Carrier d) :=
  let f := LinearMap.toContinuousLinearMap F.toLinearMap
  (f.adjoint.comp f).toLinearMap

theorem gram_inner (F : IntertwiningMap (restrict R) U) (x y : Carrier d) :
    ⟪x, gram F y⟫_ℂ = ⟪F x,F y⟫_ℂ :=
  (LinearMap.toContinuousLinearMap F.toLinearMap).adjoint_inner_right _ _

theorem gram_symmetric (F : IntertwiningMap (restrict R) U) : (gram F).IsSymmetric := by
  intro x y
  rw [gram_inner]
  exact (LinearMap.toContinuousLinearMap F.toLinearMap).adjoint_inner_left _ _

omit [CompleteSpace W] in
theorem unitary_inner (hn : ∀ g y, ‖U g y‖ = ‖y‖) (g : H N) (x y : W) :
    ⟪U g x,U g y⟫_ℂ = ⟪x,y⟫_ℂ :=
  (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (U g)).mp (hn g) x y

theorem gram_central (hR : IsType R) (hn : ∀ g y, ‖U g y‖ = ‖y‖)
    (F : IntertwiningMap (restrict R) U) : Central R (gram F) := by
  intro g
  refine LinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  have he (x : Carrier d) :
      ⟪R g.val x, gram F (R g.val y)⟫_ℂ = ⟪R g.val x, R g.val (gram F y)⟫_ℂ := by
    rw [Restriction.inner_map hR, gram_inner, gram_inner, ← restrict_apply R g,
      ← restrict_apply R g, F.isIntertwining, F.isIntertwining, unitary_inner hn]
  simpa only [Restriction.inv_apply, mul_apply_eq_comp] using he (R g.val⁻¹ x)

theorem gram_basis (hR : IsType R) (hn : ∀ g y, ‖U g y‖ = ‖y‖) :
    ∃ (ι : Type) (_ : Fintype ι) (e : OrthonormalBasis ι ℂ (Carrier d)),
      ∀ (F : IntertwiningMap (restrict R) U) (i j : ι), i ≠ j → ⟪F (e i),F (e j)⟫_ℂ = 0 := by
  obtain ⟨ι,hι,e,he⟩ := joint_basis (gram (R := R) (U := U)) gram_symmetric
    (fun F F' => (gram_central hR hn F).commute hR (gram_central hR hn F'))
  refine ⟨ι,hι,e,fun F i j hij => ?_⟩
  obtain ⟨c,hc⟩ := he F j
  rw [← gram_inner, hc, inner_smul_right, e.orthonormal.inner_eq_zero hij, mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character
end
