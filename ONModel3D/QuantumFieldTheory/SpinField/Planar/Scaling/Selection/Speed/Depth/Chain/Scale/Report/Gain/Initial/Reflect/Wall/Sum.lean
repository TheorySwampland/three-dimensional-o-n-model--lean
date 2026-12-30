module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Wall.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Summing all coarse faults and fine alarm charges with their distinct volume factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Wall

open Finset

variable {I : Finset Site} {b g d C Z f U : ℝ} {K : ℕ}

theorem fault_total (hd : 0 < d) (hd' : d ≤ 1) (hg : g ≤ 1/300) (hC : 0 ≤ C)
    (hV : (I.card : ℝ) ≤ C*d^(-(1/10:ℝ))) {W : Site → ℝ}
    (h : ∀ z ∈ I, W z ≤ C*d^(1/6:ℝ)*U^2) :
    ∑ z ∈ I, W z ≤ C^2*d^(20*g)*U^2 := by
  refine (sum_le_card_nsmul I W _ h).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hV (by positivity : 0 ≤ C*d^(1/6:ℝ)*U^2)).trans ?_
  calc
    _ = C^2*d^(-(1/10:ℝ)+1/6)*U^2 := by rw [Real.rpow_add hd]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd hd' (by linarith only [hg])) (sq_nonneg _)) (sq_nonneg _)

theorem alarm_total (hd : 0 < d) (hC : 0 ≤ C) (hf : 0 ≤ f)
    (hV : (I.card : ℝ) ≤ C*d^(-(1/10:ℝ))) (hZ : ∑ z ∈ I, decay b z ≤ Z)
    {W : Site → Fin (K^2+1) → Bool × Bool → ℝ}
    (h : ∀ z ∈ I, ∀ j e, W z j e ≤ C*d^(1/5:ℝ)*f + C*d^(20*g)*decay b z*U^2) :
    ∑ z ∈ I, ∑ j, ∑ e, W z j e ≤
      (((K:ℝ)^2+1)*4) * (C^2*d^(1/10:ℝ)*f + C*Z*d^(20*g)*U^2) := by
  let V := fun z => C*d^(1/5:ℝ)*f + C*d^(20*g)*decay b z*U^2
  have hz (z) (he : z ∈ I) : ∑ j, ∑ e, W z j e ≤ ((K:ℝ)^2+1)*4 * V z := by
    refine (sum_le_sum fun j _ => sum_le_sum fun e _ => h z he j e).trans_eq ?_
    simp only [sum_const,card_univ,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,
      nsmul_eq_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    unfold V
    ring

  refine (sum_le_sum hz).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold V
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,← mul_sum]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_right hV (by positivity : 0 ≤ C*d^(1/5:ℝ)*f)).trans_eq ?_
    rw [show d^(1/10:ℝ) = d^(-(1/10:ℝ))*d^(1/5:ℝ) by rw [← Real.rpow_add hd]; norm_num]
    ring
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ
      (show 0 ≤ C*d^(20*g) by positivity)) (sq_nonneg U)).trans_eq ?_
    ring

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
