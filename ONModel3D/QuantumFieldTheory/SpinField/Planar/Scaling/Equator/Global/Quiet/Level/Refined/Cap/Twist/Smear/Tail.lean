module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Cut
import Mathlib.Tactic.Positivity

/-! A common estimate on both tails permits exponential growth of
the preparatory vacuum rows with the size of the interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear

open Filter MeasureTheory Set
open Complex (I)
open Real (exp)
open scoped Topology Real ComplexConjugate

variable {n : ℕ} {z w : ℂ} {s t L : ℝ}
open UniqueCFT.Modular
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StandardSubspace H} {x y v : H}

theorem tail (S : StandardSubspace H) (n : ℕ) (z : ℂ) (hL : 0 ≤ L) (x : H) :
    ‖whole S n z x - cut S n z L x‖ ≤ mass n z * (exp (-(7/16)*L^2)*‖x‖) := by
  let D := (Icc (-L) L)ᶜ
  let R := exp (-(7/16)*L^2)*‖x‖
  have hi := (integrable_density n z).mul_const R
  have hR : 0 ≤ R := by unfold R; positivity
  have hm : (∫ t in D, density n z t * R) ≤ mass n z * R := by
    rw [mass,← integral_mul_const]
    exact setIntegral_le_integral hi (.of_forall fun t => mul_nonneg (nonnegative ..) hR)
  rw [whole,cut,← integral_add_compl measurableSet_Icc (integrable S n z x),add_sub_cancel_left]
  refine le_trans (norm_integral_le_of_norm_le hi.integrableOn ?_) hm
  filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with t ht
  rw [norm_smul,Complex.norm_conj,LinearIsometryEquiv.norm_map]
  exact (mul_le_mul_of_nonneg_right (exterior hL ht n z) (norm_nonneg x)).trans_eq
    (mul_assoc _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end
