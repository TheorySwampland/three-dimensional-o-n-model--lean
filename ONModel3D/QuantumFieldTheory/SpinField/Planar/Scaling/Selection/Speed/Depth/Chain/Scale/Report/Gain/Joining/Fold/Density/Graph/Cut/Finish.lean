module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Evaluation

/-! Open one real cut inside a larger program. The word functional can
vary with the visit and the wall entries with the individual cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut
open scoped Classical

variable {α β κ J : Type} [CommRing J] [Fintype κ]

theorem finish_erase (c : ℝ →+* J) (u : Slot α β → J) (W : Wall α β κ)
    (A P : Program α β) :
    (A.mul (W.erase P)).finish c u = (A.mul P).finish c u -
      ∑ q : κ × κ, (A.mul (W.inside q.1)).finish c u * u (.inr (W.key q.1 q.2)) *
        ((W.outside q.2).mul P).finish c u := by
  let L := Free.functional (fun w => u (.inl w))
  let g := fun k => u (.inr k)
  let V := Free.value c L id g
  have hs : Free.slot L id g = u := by
    funext z
    rcases z with w|k
    · rw [show L = Free.functional (fun w => u (.inl w)) from rfl,Free.slot_word,Multiset.map_id]
    · rfl
  have h (Q : Program α β) : Q.finish c u = L (V Q) := by
    rw [← hs]
    exact (Free.finish c L id g Q).symm
  have hm (Q R : Program α β) : V (Q.mul R) = V Q * V R := by
    unfold V Free.value
    rw [Program.value_mul]
  have he : V (W.erase P) = V P -
      ∑ i, (∑ j, g (W.key i j) * L (V (W.outside j) * V P)) • V (W.inside i) :=
    Free.erase c L id g W P
  simp_rw [h,hm]
  rw [he,mul_sub,map_sub,mul_sum,map_sum,Fintype.sum_prod_type]
  refine congrArg (_ - ·) (sum_congr rfl fun i _ => ?_)
  rw [mul_smul_comm,map_smul,smul_eq_mul,mul_comm,mul_sum]
  exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
