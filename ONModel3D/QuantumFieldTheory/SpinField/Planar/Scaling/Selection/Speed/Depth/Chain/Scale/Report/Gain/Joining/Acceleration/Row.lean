module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Tower
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On homogeneous arrays the entire child fibre receives one
constant coordinate. Invert the average of the projected
representatives. Individual projections need not be invertible. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

open Finset

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {C b D γ r a : ℝ} {M : ℕ}

variable {I : Type*} [Fintype I]

structure Row (I : Type*) [Fintype I] (C b D : ℝ)
    (P : E →L[ℝ] U) (S : U →L[ℝ] E) (A : E →L[ℝ] E) where
  card : (Fintype.card I : ℝ) = b^3
  child : I → U →L[ℝ] E
  propagate : U ≃L[ℝ] U
  W : U →L[ℝ] U
  bounded : ∀ i, ‖child i‖ ≤ C
  inverse : ‖W‖ ≤ C
  cost : ∀ y, ‖propagate.symm y‖ ≤ C*b^D*‖y‖
  sum : ∀ y, A (S y) = ∑ i, child i (propagate y)
  correct : ∀ y, P ((b^3 : ℝ)⁻¹ • ∑ i, child i (W y)) = y

namespace Row

variable {P : E →L[ℝ] U} {S : U →L[ℝ] E} {A : E →L[ℝ] E}
    (w : Row I C b D P S A)

def back : U →L[ℝ] U :=
  (b^3 : ℝ)⁻¹ • w.propagate.symm.toContinuousLinearMap.comp w.W

theorem lifted (x : U) : A (S (w.back x)) = (b^3 : ℝ)⁻¹ • ∑ i, w.child i (w.W x) := by
  have he : w.back x = (b^3 : ℝ)⁻¹ • w.propagate.symm (w.W x) := rfl
  rw [w.sum,he,map_smul,w.propagate.apply_symm_apply,Finset.smul_sum]
  exact sum_congr rfl fun _ _ => map_smul _ _ _

theorem right (x : U) : P (A (S (w.back x))) = x := by
  rw [w.lifted,w.correct]

theorem back_le (hb : 0 < b) : ‖w.back‖ ≤ C^2 * boost b D := by
  have hc := (norm_nonneg _).trans w.inverse
  refine w.back.opNorm_le_bound (mul_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos hb _).le)
    fun x => ?_
  have hw := (w.W.le_opNorm x).trans (mul_le_mul_of_nonneg_right w.inverse (norm_nonneg _))
  change ‖(b^3 : ℝ)⁻¹ • w.propagate.symm (w.W x)‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((w.cost _).trans
    (mul_le_mul_of_nonneg_left hw (by positivity))) (by positivity : 0 ≤ (b^3 : ℝ)⁻¹)).trans_eq ?_
  rw [boost,Real.rpow_sub hb,show b^(3:ℝ) = b^3 by norm_cast]
  ring

theorem lift_le (hb : 0 < b) : ‖A.comp (S.comp w.back)‖ ≤ C^2 := by
  have hc := (norm_nonneg _).trans w.inverse
  refine (A.comp (S.comp w.back)).opNorm_le_bound (sq_nonneg _) fun x => ?_
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,w.lifted,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have hw := (w.W.le_opNorm x).trans (mul_le_mul_of_nonneg_right w.inverse (norm_nonneg _))
  have he (i : I) : ‖w.child i (w.W x)‖ ≤ C^2 * ‖x‖ := by
    rw [sq,mul_assoc]
    exact ((w.child i).le_opNorm _).trans (mul_le_mul (w.bounded i) hw (norm_nonneg _) hc)
  have hs := (norm_sum_le _ _).trans (sum_le_sum (s := univ) fun i _ => he i)
  rw [sum_const,card_univ,nsmul_eq_mul,w.card] at hs
  exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (b^3 : ℝ)⁻¹)).trans_eq
    (inv_mul_cancel_left₀ (by positivity) _)

end Row

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
