module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A polynomial dual cost survives the sum of all spatial increments.
Part of the exponential rate remains for the time direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse

open Finset Real

def mass (a : ℕ) (d : ℝ) := ∑' i : ℕ, (1+(i:ℝ))^a*exp (-(d*i))

theorem mass_nonneg (a : ℕ) (d : ℝ) : 0 ≤ mass a d :=
  tsum_nonneg fun _ => by positivity

theorem mass_bound {d : ℝ} (hd : 0 < d) (a : ℕ) (S : Finset ℕ) :
    ∑ i ∈ S, (1+(i:ℝ))^a*exp (-(d*i)) ≤ mass a d := by
  have h₁ : Summable fun r : ℕ => (r:ℝ)^a*exp (-d)^r :=
    summable_pow_mul_geometric_of_norm_lt_one a (by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))
  have h₂ : Summable fun r : ℕ => (1+(r:ℝ))^a*exp (-(d*r)) := by
    refine (((summable_nat_add_iff 1).mpr h₁).mul_left (exp d)).congr fun r => ?_
    push_cast
    rw [pow_succ (exp (-d)),← Real.exp_natCast_mul,show (r:ℝ)+1 = 1+r by ring]
    have h₃ : exp d*exp (-d) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    calc
      _ = (1+(r:ℝ))^a*exp (r*-d)*(exp d*exp (-d)) := by ring
      _ = _ := by rw [h₃,mul_one,show (r:ℝ)*-d = -(d*r) by ring]
  exact h₂.sum_le_tsum _ fun _ _ => by positivity

variable {d c ω : ℝ} {M N s i : ℕ}

theorem first_price (hd : 0 < d) (hω : 2*d ≤ ω) (a : ℕ) (hM : M ≤ 2*N+i+4) :
    (1+(M:ℝ))^a*(1+N)*exp (-(ω*i)) ≤
      5^a*mass a d*(1+N)^(a+1)*exp (-(d*i)) := by
  have h₁ : 1+(M:ℝ) ≤ 5*(1+(N:ℝ))*(1+i) := by
    have h₂ : (M:ℝ) ≤ 2*N+(i:ℝ)+4 := by exact_mod_cast hM
    nlinarith only [h₂,Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) N,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_nonneg (α := ℝ) i)]
  have h₂ : exp (-(ω*i)) ≤ exp (-(d*i))*exp (-(d*i)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hω (Nat.cast_nonneg i)])
  have h₃ := mass_bound hd a {i}
  rw [sum_singleton] at h₃
  calc
    _ ≤ (5*(1+(N:ℝ))*(1+i))^a*(1+N)*(exp (-(d*i))*exp (-(d*i))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ a)
        (by positivity)) h₂ (Real.exp_pos _).le (by positivity)
    _ = 5^a*((1+(i:ℝ))^a*exp (-(d*i)))*(1+N)^(a+1)*exp (-(d*i)) := by
      rw [mul_pow,mul_pow,pow_succ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₃ (by positivity)) (by positivity)) (by positivity)

theorem later_price (hd : 0 < d) (hc : 2*d ≤ c) (a : ℕ) (hi : i ≤ M) :
    ∑ j ∈ Ico M s, (1+((j+1:ℕ):ℝ))^a*exp (-(c*j)) ≤
      2^a*mass a d*exp (-(d*i)) := by
  have h₁ (j : ℕ) (hj : j ∈ Ico M s) :
      (1+((j+1:ℕ):ℝ))^a*exp (-(c*j)) ≤
        2^a*((1+(j:ℝ))^a*exp (-(d*j)))*exp (-(d*i)) := by
    have h₂ : 1+((j+1:ℕ):ℝ) ≤ 2*(1+(j:ℝ)) := by
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) j]
    have h₃ : exp (-(c*j)) ≤ exp (-(d*j))*exp (-(d*i)) := by
      rw [← Real.exp_add]
      have h₄ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hi.trans (mem_Ico.mp hj).1)) hd.le
      exact Real.exp_le_exp.mpr (by linarith only [h₄,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg j)])
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₂ a) h₃
      (Real.exp_pos _).le (by positivity)).trans_eq ?_
    rw [mul_pow]
    ring
  refine (sum_le_sum h₁).trans ?_
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mass_bound hd a _) (by positivity))
    (by positivity)

theorem wide_price (hd : d ≤ 1) (hi : exp i ≤ 1+(s:ℝ)) (hs : s < 2*N) (a : ℕ) :
    (1+(s:ℝ))^a ≤ 2^(a+1)*(1+(N:ℝ))^(a+1)*exp (-(d*i)) := by
  have h₁ : exp (d*i) ≤ 1+(s:ℝ) :=
    (Real.exp_le_exp.mpr (mul_le_of_le_one_left (Nat.cast_nonneg i) hd)).trans hi
  have h₂ : 1+(s:ℝ) ≤ 2*(1+(N:ℝ)) := by
    have : (s:ℝ) < 2*N := by exact_mod_cast hs
    linarith only [this]
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),← mul_pow]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (1+(s:ℝ))^a)).trans ?_
  rw [← pow_succ]
  exact pow_le_pow_left₀ (by positivity) h₂ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse
end
