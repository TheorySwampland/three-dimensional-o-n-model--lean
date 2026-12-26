module

public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Shift
import Mathlib.Tactic

/-! The adjoint of a forward diagonal step is a forward step with a reversed transverse translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal

open MeasureTheory PhaseDiagram
open scoped Matrix InnerProductSpace

variable {N L : ℕ+} {P : Type}

theorem weight_slide (w : P → ℝ) (d : ZMod L.val) (s : Row P L) :
    weight w (slide d s) = weight w s :=
  Equiv.prod_comp (Equiv.subRight (delta L d)) (fun z => w (s z))

theorem rung_slide (x : P → Spin N) (d : ZMod L.val) (s : Row P L) :
    rung x (slide d s) = rung x s := by
  refine Fintype.sum_equiv (Equiv.subRight (delta L d)) _ _ fun z => ?_
  simp only [slide, show (Equiv.subRight (delta L d)) z = z - delta L d from rfl]
  rw [add_sub_right_comm]

theorem bridge_slide (x : P → Spin N) (d : ZMod L.val) (s t : Row P L) :
    bridge x (slide d s) (slide d t) = bridge x s t := by
  refine Fintype.sum_equiv (Equiv.subRight (delta L d)) _ _ fun z => ?_
  simp only [slide, show (Equiv.subRight (delta L d)) z = z - delta L d from rfl]
  rw [add_sub_right_comm]

theorem bridge_flip (x : P → Spin N) (s t : Row P L) :
    bridge x t (slide 1 s) = bridge x s t := by
  simp only [bridge, slide, add_sub_cancel_right, Finset.sum_add_distrib]
  rw [add_comm]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun z _ => real_inner_comm _ _)
  refine Fintype.sum_equiv (Equiv.subRight (delta L 1)) _ _ fun z => ?_
  rw [show (Equiv.subRight (delta L 1)) z = z - delta L 1 from rfl, sub_add_cancel, real_inner_comm]

variable (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ)

theorem Q_slide (d : ZMod L.val) (s t : Row P L) :
    Q L β x w (slide d s) (slide d t) = Q L β x w s t := by
  simp only [Q, Matrix.of_apply, weight_slide, rung_slide, bridge_slide]

theorem Q_flip (s t : Row P L) : Q L β x w t (slide 1 s) = Q L β x w s t := by
  simp only [Q, Matrix.of_apply, weight_slide, rung_slide, bridge_flip]
  rw [mul_comm (weight w t), add_comm (rung x t)]

variable [Fintype P] [DecidableEq P]

theorem shift_commute_Q (d : ZMod L.val) : Commute (shift P d) (Q L β x w) := by
  ext s t
  rw [shift_mul, mul_shift, ← Q_slide L β x w d s (slide (-d) t),
    slide_add, neg_add_cancel, slide_zero]

theorem transpose_shift : (Q L β x w)ᵀ * shift P 1 = Q L β x w := by
  ext s t
  rw [mul_shift, Matrix.transpose_apply, ← Q_slide L β x w 1 (slide (-1) t) s,
    slide_add, neg_add_cancel, slide_zero, Q_flip]

theorem Q_transpose : (Q L β x w)ᵀ = Q L β x w * shift P (-1) := by
  conv_rhs => rw [← transpose_shift L β x w]
  rw [mul_assoc, shift_add, add_neg_cancel, shift_zero, mul_one]

theorem Q_sq : (Q L β x w)^2 = D L β x w * shift P 1 := by
  rw [D, mul_assoc, transpose_shift, sq]

theorem shift_commute_D (d : ZMod L.val) : Commute (shift P d) (D L β x w) := by
  rw [D, Q_transpose]
  have h : Commute (shift P d) (shift P (L := L) (-1)) := by
    rw [Commute, SemiconjBy, shift_add, shift_add, add_comm]
  exact (shift_commute_Q L β x w d).mul_right ((shift_commute_Q L β x w d).mul_right h)

theorem Q_commute_D : Commute (Q L β x w) (D L β x w) := by
  rw [D, Q_transpose]
  exact (Commute.refl _).mul_right ((Commute.refl _).mul_right
    (shift_commute_Q L β x w (-1)).symm)

theorem Q_even (m : ℕ) :
    Q L β x w ^ (2*m) = D L β x w ^ m * (shift P (L := L) 1)^m := by
  rw [pow_mul, Q_sq, (shift_commute_D L β x w 1).symm.mul_pow]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal
end
