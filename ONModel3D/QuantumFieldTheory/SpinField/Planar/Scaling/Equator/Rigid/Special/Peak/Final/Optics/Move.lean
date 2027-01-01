module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Optics.Range
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Joint displacement in logarithmic scale and center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_smooth cut_compact PositiveSource)
open Equator.Quiet.Profile (gain gain_pos codim)
open Source.Lattice (Window Units chartDecay chartDecay_pos scalePrice)
open Source.Motion (D D_pos Q Q_nonneg)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Optics

variable {F : Frame} {w : Window} {m t t' s E B C R : ℝ} {c d x y : Point 2}

theorem time_move (hs : 0 < s) (t t' : ℝ) (c y : Point 2) :
    Single.length t s c y - Single.length t' s c y ≤ |t-t'| := by
  rw [sub_le_iff_le_add,← exp_le_exp,length_value hs,exp_add _ (Single.length ..),
    length_value hs,mul_add,← exp_add]
  have ht : exp t ≤ exp (|t-t'|+t') := exp_le_exp.mpr (sub_le_iff_le_add.mp (le_abs_self _))
  have hu : exp (-t) ≤ exp (|t-t'| + -t') := exp_le_exp.mpr (by linarith only [neg_le_abs (t-t')])
  rw [exp_add] at hu
  refine add_le_add ht ?_
  calc
    _ = (s * Source.quadratic (y+c)) * exp (-t) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hu
      (mul_nonneg hs.le (Source.quadratic_nonneg (y+c)))).trans_eq (by ring)

theorem At.length_change (h : At E s t c) (t' : ℝ) (d y : Point 2) :
    |Single.length t s c y - Single.length t' s d y| ≤ 2*E*(|t-t'|+‖c-d‖) := by
  have hc := h.length_spatial y (y+(d-c))
  rw [show Single.length t s c (y+(d-c)) = Single.length t s d y by
    simp only [Single.length,add_assoc,sub_add_cancel],
    show y-(y+(d-c)) = c-d by abel] at hc
  have ht : |Single.length t s d y - Single.length t' s d y| ≤ |t-t'| :=
    abs_sub_le_iff.mpr ⟨time_move h.pos ..,by rw [abs_sub_comm t]; exact time_move h.pos ..⟩
  exact (abs_sub_le _ _ _).trans ((add_le_add hc ht).trans
    (by linarith only [mul_le_mul_of_nonneg_right h.one (abs_nonneg (t-t')),abs_nonneg (t-t')]))

theorem At.center_price (h : At (exp m) s t c) :
    |Single.length t s c 0| ≤ 2+3*m := by
  have hp := exp_pos m
  have hh : s * exp (-t) ≤ exp m :=
    (mul_le_of_le_one_right h.pos.le (exp_le_one_iff.mpr (neg_nonpos.mpr h.time))).trans h.upper
  have hc := (Source.Motion.quadratic_norm c).trans
    (pow_le_pow_left₀ (norm_nonneg c) h.center 2)
  have he : exp 1 + 1 ≤ exp 2 := by
    have h₁ : 2 ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith only [h₁]
  rw [abs_of_nonneg (h.length_nonneg _),← exp_le_exp,length_value h.pos,zero_add,
    exp_add 2,show exp (3*m) = exp m ^ 3 by rw [mul_comm,exp_mul]; norm_cast]
  exact (add_le_add h.late (mul_le_mul hh hc (Source.quadratic_nonneg _) hp.le)).trans
    (by linarith only [mul_le_mul_of_nonneg_right he (pow_pos hp 3).le])

end Optics

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
