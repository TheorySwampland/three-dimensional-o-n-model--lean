module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Encode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Position

/-! On the polynomial table a similarity acts simultaneously on coordinates and units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Mobius.Table (zoom push_X)
open Critical (Spacing)

variable (Δ : ℝ)

theorem encode_pattern (p : Pattern) (τ : Spacing) :
    encode Δ (word ℝ (p.at τ Frame.unit)) = p.product Δ τ := by
  rw [encode_word,← p.allLegs_unit,allLegs]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ite_eq_left (p.plain _ _ i)]

theorem fieldAt_place (q : Sphere) (l : Leg) :
    fieldAt Δ (placeLeg q l) = zoom Δ q.1 q.2.val (fieldAt Δ l) := by
  change (q.2.val * l.2.1.val)^Δ • MvPolynomial.X (l.2.2,q.1 + q.2.val • l.1) =
    zoom Δ q.1 q.2.val (l.2.1.val^Δ • MvPolynomial.X (l.2.2,l.1))
  rw [zoom,map_smul,push_X,← MvPolynomial.smul_eq_C_mul,smul_smul,
    Real.mul_rpow q.2.property.le l.2.1.property.le,mul_comm (q.2.val^Δ)]

theorem encode_affine (q : Sphere) (y : Space ℝ) :
    encode Δ (affine ℝ q y) = zoom Δ q.1 q.2.val (encode Δ y) := by
  induction y using AddMonoidAlgebra.induction_on with
  | of w =>
    change encode Δ (affine ℝ q (AddMonoidAlgebra.single w 1)) =
      zoom Δ q.1 q.2.val (encode Δ (AddMonoidAlgebra.single w 1))
    rw [affine_single,encode_single,encode_single,one_smul,one_smul,
      Multiset.map_map,map_multiset_prod,Multiset.map_map]
    exact congrArg Multiset.prod (congrArg (fun f => w.map f) (funext (fieldAt_place Δ q)))
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | smul _ _ hy => simp only [map_smul,hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
