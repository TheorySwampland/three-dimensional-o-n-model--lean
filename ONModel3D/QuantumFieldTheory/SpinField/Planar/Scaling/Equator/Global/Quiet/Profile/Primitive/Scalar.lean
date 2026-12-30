module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform third-order bound is stable under a scalar update.
The same estimate applies after the primitive has been frozen. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

open Real Set

variable {p : Control} {B x y r a A Y V : ℝ}

private theorem added (hY : Y ≤ p.vector * budget 4 x r a)
    (hV : V ≤ budget 4 x r a) :
    p.C * (3 * exp x * (Y + V)) + 3 * exp x * (p.C * (p.C * Y)) ≤
      p.gain * budget 3 x r a := by
  have h := mul_le_mul_of_nonneg_left (add_le_add hY hV)
    (by positivity : 0 ≤ 3 * exp x)
  have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY p.pos.le) p.pos.le
  refine (add_le_add (mul_le_mul_of_nonneg_left h p.pos.le)
    (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 3 * exp x))).trans_eq ?_
  rw [← budget_scale,Control.gain]
  ring

theorem scalar_step (hB : B ∈ Icc 4 p.C) (ha : 0 ≤ a) (hr : r ∈ Ioc 0 p.c)
    (hA : A ≤ p.scalar * budget 3 x r a)
    (hY : Y ≤ p.vector * budget 4 x r a) (hV : V ≤ budget 4 x r a) :
    B ^ (-6:ℝ) * A + p.C * (3 * exp x * (Y + V)) + 3 * exp x * (p.C * (p.C * Y)) ≤
      p.scalar * budget 3 (x+log B) r a := by
  have hb : 1 ≤ B := le_trans (by norm_num) hB.1
  have he := budget_near ha hr (le_add_of_nonneg_right (log_nonneg hb) : x ≤ x + log B)
    (by rw [add_sub_cancel_left]; exact (p.step hB).2)
  have h₁ : B ^ (-6:ℝ) * A ≤ p.scalar * ((1/2) * budget 3 (x + log B) r a) := by
    refine (mul_le_mul_of_nonneg_left hA (rpow_nonneg (zero_le_one.trans hb) _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (budget_decay ha hr hB x) p.scalar_pos.le
  rw [add_assoc]
  refine (add_le_add h₁ ((added hY hV).trans
    (mul_le_mul_of_nonneg_left he p.gain_pos.le))).trans_eq ?_
  rw [Control.scalar]
  ring

theorem scalar_finish (ha : 0 ≤ a) (hr : r ∈ Ioc 0 p.c)
    (hx : x ≤ y) (hy : y-x ≤ p.span) (hA : A ≤ p.scalar * budget 3 x r a) :
    p.C * A ≤ p.cost * budget 3 y r a := by
  refine (mul_le_mul_of_nonneg_left (hA.trans
    (mul_le_mul_of_nonneg_left (budget_near ha hr hx hy) p.scalar_pos.le)) p.pos.le).trans ?_
  rw [mul_left_comm p.scalar,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg p.pos.le p.vector_pos.le)) (budget_nonneg _ _ _ ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive
