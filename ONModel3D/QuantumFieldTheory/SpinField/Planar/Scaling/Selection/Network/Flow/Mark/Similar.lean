module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Commutation

/-! A common similarity transports each template from its unit sphere and is invertible on every open state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Critical (Spacing)
open Speed.Depth.Radial.Magnetic.Word

variable {J : Type} [CommRing J]

def undo (q : Sphere) : Sphere :=
  (-(q.2.val⁻¹ • q.1),⟨q.2.val⁻¹,inv_pos.mpr q.2.property⟩)

theorem undo_place (q : Sphere) (x : Leg) : placeLeg (undo q) (placeLeg q x) = x := by
  refine Prod.ext ?_ (Prod.ext (Subtype.ext ?_) rfl)
  · change -(q.2.val⁻¹ • q.1) + q.2.val⁻¹ • (q.1 + q.2.val • x.1) = _
    rw [smul_add,inv_smul_smul₀ q.2.property.ne',neg_add_cancel_left]
  change q.2.val⁻¹ * (q.2.val * x.2.1.val) = _
  rw [inv_mul_cancel_left₀ q.2.property.ne']

theorem undo_affine (q : Sphere) (y : Space J) : affine J (undo q) (affine J q y) = y := by
  refine token_ext (U := (affine J (undo q)).comp (affine J q)) (V := AlgHom.id J _) ?_ y
  intro i
  rw [AlgHom.comp_apply,affine_token,affine_token,undo_place]
  rfl

theorem affine_pattern (J : Type) [CommRing J] (q : Sphere) (τ : Spacing) (p : Pattern) :
    affine J q (word J (p.at τ Frame.unit)) = word J (p.at τ q) := by
  rw [affine_product,word]
  refine Finset.prod_congr rfl fun i _ => congrArg (token J) ?_
  refine Prod.ext ?_ (Prod.ext (Subtype.ext ?_) rfl)
  · change q.1 + q.2.val • ((0 : QFTInfra.Foundation.Point 2) + (1:ℝ) • p.point i) = _
    rw [one_smul,zero_add]
    rfl
  change q.2.val * (τ.val*1) = τ.val * q.2.val
  rw [mul_one,mul_comm]

theorem Similar.of_single {L : Space J →ₗ[J] J}
    (h : ∀ q (w : Multiset Leg), L (AddMonoidAlgebra.single (w.map (placeLeg q)) 1) =
      L (AddMonoidAlgebra.single w 1)) : Similar L := by
  intro q y
  induction y using AddMonoidAlgebra.induction_on with
  | of w =>
    change L (affine J q (AddMonoidAlgebra.single w 1)) = _
    rw [affine_single]
    exact h q w
  | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul _ _ hy => rw [map_smul,map_smul,map_smul,hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
