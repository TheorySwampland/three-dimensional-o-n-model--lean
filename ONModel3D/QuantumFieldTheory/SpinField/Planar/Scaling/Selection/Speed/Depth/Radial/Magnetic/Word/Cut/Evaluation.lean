module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Free

/-! Closing a program and reading the resulting scalars agrees with
applying the functional once to the open word. Erasure therefore acts
linearly on the open algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Free

open Finset
open scoped Classical

variable {J δ α β κ : Type} [CommRing J] [Fintype κ]
    (c : ℝ →+* J) (L : Space J δ →ₗ[J] J) (x : α → δ) (g : β → J)

private theorem closed_product (w : Multiset (Slot α β)) :
    (w.map (algebraMap J (Space J δ) ∘ slot L x g)).prod =
      algebraMap J _ (w.map (slot L x g)).prod := by
  induction w using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero,Multiset.prod_zero,map_one]
  | cons i w h => rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,
      Multiset.prod_cons,h,map_mul,Function.comp_apply]

theorem finish (P : Program α β) :
    L (value c L x g P) = P.finish c (slot L x g) := by
  rw [value,Program.value,map_sum,Program.finish]
  refine sum_congr rfl fun i _ => ?_
  rw [closed_product,RingHom.comp_apply,mul_right_comm,← map_mul,← Algebra.smul_def,
    map_smul,smul_eq_mul,mul_right_comm]
  rfl

theorem finish_scalar (P : Program α β) :
    P.finish ((algebraMap J (Space J δ)).comp c) (algebraMap J _ ∘ slot L x g) =
      algebraMap J _ (L (value c L x g P)) := by
  rw [finish,Program.finish,Program.finish,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [closed_product,map_mul,map_mul,RingHom.comp_apply,Function.comp_apply]

theorem erase (W : Wall α β κ) (P : Program α β) :
    value c L x g (W.erase P) = value c L x g P -
      ∑ i, (∑ j, g (W.key i j) * L (value c L x g (W.outside j) * value c L x g P)) •
        value c L x g (W.inside i) := by
  unfold value
  rw [Wall.value_erase]
  refine congrArg (_ - ·) (sum_congr rfl fun i _ => ?_)
  rw [Algebra.smul_def,mul_comm,map_sum]
  refine congrArg (· * _) (sum_congr rfl fun j _ => ?_)
  rw [finish_scalar,value,Program.value_mul,map_mul (algebraMap J (Space J δ)),Function.comp_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Free
end
