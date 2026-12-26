module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Slice

/-! Recover the cell size gains in record units and keep a geometric decay for
the sum over the dyadic diameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D T : Finset ι} {d : ι → ℕ}
  {q R b ρ θ : ℝ} {r : ℕ}

theorem rate_scale (hR : 0 < R) (hq : 1 ≤ q) (ht : 0 ≤ θ) (ht' : θ ≤ 1/4)
    (h : T ⊆ D) (hd : ∀ i ∈ D, 1 ≤ d i) (hw : ∀ i ∈ D \ T, R/q ≤ 16 * d i) :
    rate T (R/q) d θ ≤ (16 * q^(1/4:ℝ))^Fintype.card ι * rate D R d θ := by
  have hq₀ := zero_lt_one.trans_le hq
  have hb := Real.one_le_rpow hq (by norm_num : (0:ℝ) ≤ 1/4)
  have hz : 1 ≤ 16 * q^(1/4:ℝ) := by linarith
  have hpr (i : ι) (hi : i ∈ D) : (if i ∈ T then (R/q/d i)^(-θ) else 1) ≤
      (16 * q^(1/4:ℝ)) * (R/d i)^(-θ) := by
    have hdi := hd i hi
    have h0 : (0:ℝ) < d i := by positivity
    have he := Real.rpow_le_rpow_of_exponent_le hq ht'
    split
    · rw [div_right_comm,Real.div_rpow (by positivity) hq₀.le,Real.rpow_neg hq₀.le,
        div_inv_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (he.trans (by linarith)) (by positivity)
    · rename_i hn
      have h₁ : R/d i ≤ 16*q := by
        rw [div_le_iff₀ h0]
        have hs := (div_le_iff₀ hq₀).mp (hw i (mem_sdiff.mpr ⟨hi,hn⟩))
        linarith
      rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,one_le_div (by positivity)]
      refine (Real.rpow_le_rpow (by positivity) h₁ ht).trans ?_
      rw [Real.mul_rpow (by norm_num) hq₀.le]
      exact mul_le_mul (Real.rpow_le_self_of_one_le (by norm_num) (by linarith)) he
        (by positivity) (by norm_num)
  have ha := prod_le_prod₀ (s := D) (fun i _ => by split <;> positivity) hpr
  rw [prod_ite, filter_mem_eq_inter, inter_eq_right.mpr h, prod_const_one, mul_one,
    prod_mul_distrib,prod_const] at ha
  exact ha.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz (card_le_univ _))
    (rate_nonneg hR.le))

theorem dyadic_slot (hR : 0 < R) (hq : 1 ≤ q) (hρ : ρ ≤ 1.0001) :
    (b * (R/(R/q))^ρ)^2 * (R/q)^3 * (16 * q^(1/4:ℝ)) ≤
      16 * (R^3*b^2) * q^(-(1/2):ℝ) := by
  have hq₀ := zero_lt_one.trans_le hq
  have he : (q^ρ)^2 * q^(1/4:ℝ) / q^3 = q^(ρ*2+1/4-3) := by
    rw [← Real.rpow_natCast (q^ρ) 2, ← Real.rpow_mul hq₀.le, ← Real.rpow_add hq₀,
      ← Real.rpow_natCast q 3, ← Real.rpow_sub hq₀]
    norm_num
  rw [show R/(R/q) = q by field_simp,mul_pow,div_pow]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hq (show ρ*2+1/4-3 ≤ -(1/2) by linarith)) (by positivity))
  rw [← he]
  ring

theorem dyadic_power (hR : 0 < R) (hq : 1 ≤ q) (hρ : ρ ≤ 1.0001) (hr : 2 ≤ r) :
    ((b * (R/(R/q))^ρ)^r)^2 * (R/q)^(3*r) * (16 * q^(1/4:ℝ))^r ≤
      16^r * (R^3*b^2)^r * (q^(-(1/2):ℝ))^2 := by
  have hp : 0 ≤ q^(-(1/2):ℝ) := by positivity
  have h₁ := Real.rpow_le_one_of_one_le_of_nonpos hq (by norm_num : (-(1/2):ℝ) ≤ 0)
  rw [← pow_mul, mul_comm r 2,pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) (dyadic_slot hR hq hρ) r).trans ?_
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp h₁ hr) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
