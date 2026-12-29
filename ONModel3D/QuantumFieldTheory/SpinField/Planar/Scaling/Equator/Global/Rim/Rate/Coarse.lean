module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Initial bounds for the rim iteration

The two smaller openings are charged at a single fixed contraction.
Above unit radius the power pays for the additive cost at each step. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate

open Filter
open scoped Topology

theorem coarse {f : ℝ → ℝ} {ρ D : ℝ} (hρ : 0 < ρ)
    (hs : 2*ρ^(1/16:ℝ) < 1) (hd : 0 ≤ D)
    (h₁ : ∀ r, 0 < r → r ≤ 1 → f r ≤ D)
    (h₂ : ∀ r, 0 < r → f r ≤ D + 2*f (ρ*r)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → f r ≤ C*(1+r)^(1/16:ℝ) := by
  have hl : ρ < 1 := by
    by_contra! h
    linarith only [hs,Real.one_le_rpow h (by norm_num : (0:ℝ) ≤ 1/16)]
  let K := 2*D/(1-2*ρ^(1/16:ℝ))
  have hk : 0 ≤ K := div_nonneg (by positivity) (sub_pos.mpr hs).le
  have he : K * (1-2*ρ^(1/16:ℝ)) = 2*D := div_mul_cancel₀ _ (sub_pos.mpr hs).ne'
  have h (n : ℕ) (r : ℝ) (hr : 0 < r) (hn : ρ^n*r ≤ 1) :
      f r ≤ D + K*r^(1/16:ℝ) := by
    induction n generalizing r with
    | zero =>
      rw [pow_zero,one_mul] at hn
      exact (h₁ r hr hn).trans (le_add_of_nonneg_right (by positivity))
    | succ n ih =>
      by_cases hb : r ≤ 1
      · exact (h₁ r hr hb).trans (le_add_of_nonneg_right (by positivity))
      rw [pow_succ,mul_assoc] at hn
      have hi := ih _ (mul_pos hρ hr) hn
      rw [Real.mul_rpow hρ.le hr.le] at hi
      have hp := le_mul_of_one_le_right (by positivity : 0 ≤ 2*D)
        (Real.one_le_rpow (le_of_not_ge hb) (by norm_num : (0:ℝ) ≤ 1/16))
      conv_rhs at hp => rw [← he]
      linarith only [hp,hi,h₂ r hr]
  refine ⟨D+K,add_nonneg hd hk,fun r hr => ?_⟩
  obtain ⟨n,hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hl).mul_const r).eventually
    (ge_mem_nhds (by simp : 0*r < (1:ℝ)))).exists
  rw [add_mul]
  exact (h n r hr hn).trans (add_le_add
    (le_mul_of_one_le_right hd (Real.one_le_rpow (le_add_of_nonneg_right hr.le) (by norm_num)))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le
      (le_add_of_nonneg_left zero_le_one) (by norm_num)) hk))

theorem log_prior {G : ℝ → ℝ → ℝ} {D q₀ : ℝ} (hd : 0 ≤ D)
    (h : ∀ r q, 0 < r → 0 < q → q ≤ q₀ → G r q ≤ D*(1+Real.log (2+r))*Real.sqrt q)
    (hq : q₀ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r q, 0 < r → 0 < q → q ≤ q₀ →
      G r q ≤ C*(1+r)^(1/5:ℝ)*q^(1/4:ℝ) := by
  refine ⟨11*D,by positivity,fun r q hr hp hu => ?_⟩
  have ha : 1 ≤ (1+r)^(1/5:ℝ) :=
    Real.one_le_rpow (le_add_of_nonneg_right hr.le) (by norm_num)
  have hl : 1 + Real.log (2+r) ≤ 11*(1+r)^(1/5:ℝ) := by
    have he : 2+r ≤ 2*(1+r) := by linarith
    have ht := Real.rpow_le_rpow (show 0 ≤ 2+r by positivity) he
      (show (0:ℝ) ≤ 1/5 by norm_num)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at ht
    have hb := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (1:ℝ)/5 ≤ 1)
    rw [Real.rpow_one] at hb
    linarith only [ha,ht,Real.log_le_rpow_div (by positivity : 0 ≤ 2+r)
      (show (0:ℝ) < 1/5 by norm_num),mul_le_mul_of_nonneg_right hb (zero_le_one.trans ha)]
  refine (h r q hr hp hu).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (by positivity))
  · exact (mul_le_mul_of_nonneg_left hl hd).trans_eq (by ring)
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_ge hp (hu.trans hq) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate
