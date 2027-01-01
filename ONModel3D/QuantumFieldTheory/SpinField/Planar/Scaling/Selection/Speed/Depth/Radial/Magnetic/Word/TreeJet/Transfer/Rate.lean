module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer.Reverse

/-! A polynomial number of active layers absorbs the logarithmic loss in the reverse law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer

open Filter Real
open scoped Topology

theorem allowance (K : ℕ) {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ j : ℕ in atTop, ∀ n : ℕ, j^(2*K+1) ≤ n →
      8 * (C * (1+(n:ℝ))^2 * exp (-(c*((n:ℝ)-(↑(n/2:ℕ):ℝ))))) ≤ exp (-(((j:ℝ)^2)^K)) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 2
    (exp_pos (-(c/4))).le (exp_lt_one_iff.mpr (by linarith))).const_mul (32*C)
  rw [mul_zero] at h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually_lt_const zero_lt_one)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4/c))] with j hj hj₁ hj₂ n hn
  have hjn : j ≤ n := (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hj₁.trans hjn
  have ht : ((j:ℝ)^2)^K ≤ c/4 * n := by
    have hs : (j:ℝ)^(2*K+1) ≤ n := by exact_mod_cast hn
    rw [pow_succ,pow_mul] at hs
    have h₁ : 1 ≤ c/4*j := by linarith only [(div_le_iff₀' hc).mp hj₂]
    calc
      _ ≤ (c/4*j)*(((j:ℝ)^2)^K) := le_mul_of_one_le_left (by positivity) h₁
      _ = c/4*(((j:ℝ)^2)^K*j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  have h₂ : (↑(n/2:ℕ):ℝ)*2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 2
  have hu := (hN n (hj.trans hjn)).le
  rw [← Real.exp_natCast_mul] at hu
  have hw : 8*(C*(1+(n:ℝ))^2) ≤ 32*C*(n:ℝ)^2 := by
    have hs := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1+n)
      (show (1:ℝ)+n ≤ 2*n by linarith only [hn']) 2
    nlinarith only [mul_le_mul_of_nonneg_left hs hC.le]
  calc
    _ ≤ (32*C*((n:ℝ)^2*exp ((n:ℝ)* (-(c/4))))) * exp (-(((j:ℝ)^2)^K)) := by
      rw [← mul_assoc,← mul_assoc (32*C),mul_assoc (32*C*_ : ℝ),← exp_add]
      exact mul_le_mul hw (exp_le_exp.mpr (by nlinarith only [ht,mul_le_mul_of_nonneg_left h₂ hc.le]))
        (exp_pos _).le (by positivity)
    _ ≤ _ := mul_le_of_le_one_left (exp_pos _).le hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer
end
