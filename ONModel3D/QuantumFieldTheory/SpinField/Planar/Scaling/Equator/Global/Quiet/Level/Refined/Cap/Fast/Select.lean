module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Fast.Weight
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose a single linear sampling rate that pays for an exponential number of tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Fast


open Filter Real
open Read.Mix (direction norm_direction direction_unit)
open Blend (loss loss_pos Polynomial Affine Price)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x y : H} {Y Z W : H →L[ℂ] H}
    {k C A ε P : ℝ} {m n : ℕ} {f : H → ℝ}

variable {d t : ℝ}

theorem absorbs (B D : ℝ) (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) :
    ∀ᶠ n : ℕ in atTop, D*loss (B*n) m * a^n ≤ b^n := by
  have hb' := ha.trans_lt hb
  have h := div_nonneg ha hb'.le
  have ht := (div_lt_one hb').mpr hb
  have hv := tendsto_pow_const_mul_const_pow_of_lt_one m h ht
  have hu := tendsto_pow_atTop_nhds_zero_of_lt_one h ht
  have hh := ((hv.const_mul ((4*B)^m)).add (hu.const_mul (m.factorial:ℝ))).const_mul D
  filter_upwards [hh.eventually_le_const (by simp : D*((4*B)^m*0+m.factorial*0) < 1)]
    with n hn
  rw [← div_le_one (pow_pos hb' n),mul_div_assoc,← div_pow,loss,
    ← mul_assoc 4 B,mul_pow,mul_assoc,add_mul,mul_assoc]
  exact hn

structure Scale (A P ε t : ℝ) (m : ℕ) (n : ℕ) (k : ℝ) : Prop where
  large : 4 ≤ k
  degree : 2*(m:ℝ) ≤ k
  error : 2*exp (-k) ≤ t^n
  price : P^n*loss (A*(5*k)) m ≤ (2*P)^n
  tail : 256*(P^n*A^m)*Refined.Transfer.weight m k ≤ ε^n

theorem select (A : ℝ) (m : ℕ) (hp : 1 ≤ P) (he : 0 < ε) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, ∃ k, Scale A P ε t m n k := by
  have hp' := zero_lt_one.trans_le hp
  have h₁ := tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const (half_pos ht)
  have h₂ := tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const (div_pos he hp')
  obtain ⟨d,hd,h₁,h₂⟩ := ((eventually_ge_atTop 1).and (h₁.and h₂)).exists
  have hd' := zero_lt_one.trans_le hd
  have hv : Tendsto (fun n : ℕ => d*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hd'
  have hu := absorbs (A*(5*d)) 1 m zero_le_one (by norm_num : (1:ℝ) < 2)
  have hb := absorbs (5*d) (256*A^m) m (show 0 ≤ P*exp (-d) by positivity)
    ((lt_div_iff₀' hp').mp h₂)
  filter_upwards [hu,hb,hv.eventually_ge_atTop 4,hv.eventually_ge_atTop (2*m),
    eventually_ge_atTop 1] with n hu hb hk hm hn
  refine ⟨_,hk,hm,?_,?_,?_⟩
  · rw [mul_comm d,← mul_neg,exp_natCast_mul]
    have hl := pow_le_pow_left₀ (exp_pos (-d)).le h₁.le n
    refine (mul_le_mul_of_nonneg_left hl zero_le_two).trans ?_
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn)
      (by positivity)
  · rw [mul_pow,mul_comm ((2:ℝ)^n),← mul_assoc 5 d,← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [one_pow,one_mul,mul_one] using hu
  rw [Refined.Transfer.weight,← mul_assoc 5 d,mul_comm d (n:ℝ),← mul_neg,exp_natCast_mul]
  rw [mul_pow] at hb
  convert hb using 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Fast
end
