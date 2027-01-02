module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The half order reserved at each step pays for every site in the quadratic box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Real (exp log)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

theorem quadratic_box_card :
    ∃ K > (0:ℝ), ∀ (b : ℝ), 2 ≤ b → ∀ i n : ℕ, n ≤ (1+i)^2 →
      ((box n).card:ℝ) ≤ K * b^(i/2) := by
  obtain ⟨L,hL,hl⟩ := Carrier.power_decay 6 (Real.log_pos one_lt_two)
  refine ⟨27*5^3*L,by positivity,fun b hb i n hn => ?_⟩
  let j := i/2
  have h₀ : (1:ℝ)+i ≤ 2*(1+j) := by exact_mod_cast (show 1+i ≤ 2*(1+j) by unfold j; omega)
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ (1:ℝ)+i) h₀ 2
  have h₂ : (1:ℝ)+n ≤ 5*(1+j)^2 := by
    have hv : (n:ℝ) ≤ (1+i:ℝ)^2 := by exact_mod_cast hn
    have hw : 1 ≤ (1+j:ℝ)^2 := one_le_pow₀ (by simp)
    linarith only [h₁,hv,hw]
  have hv : ((box n).card:ℝ) ≤ 27*(5*(1+(j:ℝ))^2)^3 :=
    (Carrier.Balance.box_size (Nat.le_succ n)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ _) (by norm_num))
  have h₃ : (1+(j:ℝ))^6 ≤ L*2^j := by
    have hlog := Real.log_pos (show (1:ℝ)<2 by norm_num)
    have he := (hl j (Nat.cast_nonneg _)).trans (mul_le_of_le_one_right hL.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
    rw [Real.exp_neg,mul_comm (log 2),Real.exp_natCast_mul,Real.exp_log zero_lt_two,
      ← div_eq_mul_inv,div_le_iff₀ (by positivity)] at he
    exact he
  calc
    _ ≤ 27*(5*(1+(j:ℝ))^2)^3 := hv
    _ = 27*5^3*(1+(j:ℝ))^6 := by ring
    _ ≤ 27*5^3*(L*2^j) := mul_le_mul_of_nonneg_left h₃ (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two hb _) (by positivity)

def boxAllowance : ℝ := quadratic_box_card.choose

theorem boxAllowance_pos : 0 < boxAllowance := quadratic_box_card.choose_spec.1

theorem quadratic_nonempty (n : ℕ) : (box n).Nonempty := by
  rw [← Finset.card_pos,box_card]
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
