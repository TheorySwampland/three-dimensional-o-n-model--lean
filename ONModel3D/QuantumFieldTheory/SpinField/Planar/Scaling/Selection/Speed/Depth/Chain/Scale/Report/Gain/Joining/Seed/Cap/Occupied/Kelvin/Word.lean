module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Perturb

/-! Encoding the inverted leg gives exactly the polynomial push with its primary coefficient. Distinct words are evaluated by the physical kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin

open Finset Critical Network Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Initial.Window (encoded)
open Reverse (Outside product)
open scoped Classical

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {c : Point 2} {r : Spacing}
    {x : ι → Leg} {y : ι' → Leg}

theorem field_opposite (Δ : ℝ) {x : Leg} (hx : Outside c r.val x) :
    encode Δ (token ℝ (Reverse.opposite c r.val x)) =
      opposite c r Δ (encode Δ (token ℝ x)) := by
  have h := Reverse.reflected_leg r.property (hx.ne r.property)
  rw [encode_token,encode_token,Network.Flow.fieldAt,Network.Flow.fieldAt,h.center,h.unit,h.color,
    Real.mul_rpow (Reverse.dilation_pos r.property (hx.ne r.property)).le x.2.1.property.le,
    opposite,map_smul,Mobius.Table.push_X,← MvPolynomial.smul_eq_C_mul,
    smul_smul,mul_comm]

theorem word_opposite (Δ : ℝ) (hx : ∀ i, Outside c r.val (x i)) :
    encode Δ (product (Reverse.opposite c r.val ∘ x)) =
      opposite c r Δ (encode Δ (product x)) := by
  simp only [product,map_prod,Function.comp_apply]
  exact prod_congr rfl fun i _ => field_opposite Δ (hx i)

theorem word_law (K : Interaction.Kernel 2) (Δ : ℝ)
    (hi : Function.Injective fun i => (x i).1) :
    Grade.law K Δ (product x) = Mobius.Table.value K (encode Δ (product x)) := by
  let e := (Fintype.equivFin ι).symm
  let w : Network.Flow.Family := ⟨_,fun i => .inl (x (e i))⟩
  have he : product x = Mark.word ℝ w := (Equiv.prod_comp e (token ℝ ∘ x)).symm
  rw [he]
  exact (Grade.law_moment K Δ w).trans (ite_eq_left (hi.comp e.injective))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin
end
