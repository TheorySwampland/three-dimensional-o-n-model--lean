module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Coin.Regular
import Mathlib.Tactic.FieldSimp

/-! A uniform error in the repeated coordinate readings gives an operator
norm bound independent of the repetition count. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin

open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

private theorem repeated (hn : 0 < n) (D : (I → ℝ) →L[ℝ] ℝ) (v : I → ℝ) :
    D v = ∑ j : Fin n × I, D (Pi.single j.2 1) * (v j.2 / n) := by
  have hp : 0 < (n:ℝ) := by positivity
  have h : v = ∑ i, v i • Pi.single i (1:ℝ) := by
    funext j
    simp [Pi.single_apply]
  have hv := congrArg D h
  rw [map_sum] at hv
  refine hv.trans ?_
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul]
  field_simp

theorem norm_estimate (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (D E : (I → ℝ) →L[ℝ] ℝ)
    (C : Fin n × I → ℝ) (h : ∀ v, E v = ∑ j, C j * (v j.2 / n))
    (hc : ∀ j, |C j - D (Pi.single j.2 1)| ≤ r) :
    ‖E-D‖ ≤ Fintype.card I * r := by
  have hp : 0 < (n:ℝ) := by positivity
  refine (E-D).opNorm_le_bound (by positivity) fun v => ?_
  rw [sub_apply,h,repeated hn D,← sum_sub_distrib,Real.norm_eq_abs]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (r*(‖v‖/n)) ?_).trans_eq ?_)
  · intro j _
    rw [← sub_mul,abs_mul,abs_div,abs_of_pos hp]
    exact mul_le_mul (hc j) (div_le_div_of_nonneg_right
      ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm v j.2)) hp.le)
      (by positivity) hr
  · rw [card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
    field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin
