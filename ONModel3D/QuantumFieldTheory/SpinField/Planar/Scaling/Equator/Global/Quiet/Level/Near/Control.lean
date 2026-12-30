module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Approx.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Slit.Prepare
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Approx.Tail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A small unnormalized vector prepared at a fixed rate has a
small relative entropy budget. The starting scale of the sequence
is chosen after taking the difference of two purifications. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near

open Filter Real
open Corner.Mix (budget)
open Corner.Approx (Controlled prepared_bound sum_bound tail_bound)
open Read (SlitReady SlitPrepared SlitFit)
open UniqueCFT.Entropy.PulseWord.Algebra (Approximable)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {x Ω : H} {A s t : ℝ}

private theorem small_budget (hΩ : ‖Ω‖ = 1) (hA : 1 ≤ A) (hs : 1 ≤ s)
    {Y : H →L[ℂ] H} (hY : Y ∈ M.commutant) (hy : ‖Y‖ ≤ exp (4*(2*s)^16))
    (he : s^15*‖Y Ω‖ ≤ 2*A) :
    budget M (Y Ω) Ω ≤ (3000000*A^2)/s^6 := by
  have hp := zero_lt_one.trans_le hs
  have h₀ := zero_lt_one.trans_le hA
  have h₁ := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hs (by decide : 6 ≤ 15)) (norm_nonneg (Y Ω))
  have h₂ (k : ℕ) (hk : k ≤ 30) := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hs hk) (sq_nonneg ‖Y Ω‖)
  have h₃ := pow_le_pow_left₀ (by positivity) he 2
  have h₄ : A ≤ A^2 := by rw [sq]; exact le_mul_of_one_le_left h₀.le hA
  rw [le_div_iff₀ (pow_pos hp _)]
  refine (mul_le_mul_of_nonneg_right (prepared_bound hΩ hY hy) (by positivity)).trans ?_
  linarith only [h₁,he,h₂ 22 (by decide),h₂ 6 (by decide),h₃,h₄,sq_nonneg A]

private theorem at_dyadic (hΩ : ‖Ω‖ = 1) (hA : 1 ≤ A) (hs : 1 ≤ s)
    {Y Z : H →L[ℂ] H} (n : ℕ) (hy : SlitFit M Ω x A 3 (2^n*s) Y)
    (hz : SlitFit M Ω x A 3 (2^(n+1)*s) Z) :
    budget M ((Z-Y) Ω) Ω ≤ (3000000*A^2/s^6)*(1/16)^n := by
  have h : 1 ≤ (2:ℝ)^n*s := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hs
  rw [pow_succ',mul_assoc] at hz
  refine (small_budget hΩ hA h (sub_mem hz.remote hy.remote)
    (hy.next_norm h hz) (hy.difference h hz)).trans ?_
  rw [mul_pow,← pow_mul,mul_comm n,pow_mul,div_mul_eq_div_div_swap,one_div,inv_pow,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

theorem control (hm : Approximable M) (hΩ : ‖Ω‖ = 1) (hx : SlitReady M Ω x A 3)
    (hs : 1 ≤ s) (he : s^15*‖x‖ ≤ A) :
    Controlled M x Ω (234000000*A^2/s^6) := by
  have hs' := zero_lt_one.trans_le hs
  have hA := zero_lt_one.trans_le hx.one
  choose Y hY using fun n : ℕ => hx.at_scale (2^n*s)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hs)
  have h₀ : SlitFit M Ω x A 3 s (Y 0) := by simpa only [pow_zero,one_mul] using hY 0
  have hn : ‖Y 0‖ ≤ exp (4*(2*s)^16) :=
    h₀.norm.trans (exp_le_exp.mpr (by linarith only [one_le_pow₀ hs (n := 16)]))
  have hv : s^15 * ‖Y 0 Ω‖ ≤ 2*A := by
    have h₁ := norm_sub_le x (x-Y 0 Ω)
    rw [sub_sub_cancel] at h₁
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ s^15)).trans ?_
    rw [mul_add,two_mul]
    exact add_le_add he h₀.error
  have hp := small_budget hΩ hx.one hs h₀.remote hn hv
  have hd : 0 < 3000000*A^2/s^6 := by positivity
  have hy (n) := (hY n).remote
  have hh := tail_bound hm hΩ hy hd (fun n => at_dyadic hΩ hx.one hs n (hY n) (hY (n+1))) 0
  refine ⟨Y,hy,?_,fun n => ?_⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul A
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => dist_nonneg) fun n => ?_
    rw [dist_comm,dist_eq_norm,one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀' (by positivity)]
    have h₁ : 1 ≤ (2:ℝ)^n*s := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hs
    have h₂ : (2:ℝ)^n ≤ (2^n*s)^15 := (le_mul_of_one_le_right (by positivity) hs).trans
      (le_self_pow₀ h₁ (by decide))
    exact (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)).trans (hY n).error
  have hb := hh n
  rw [zero_add,pow_zero,mul_one] at hb
  have hu := sum_bound hm hΩ (sub_mem (hy n) h₀.remote) h₀.remote
  rw [← add_apply,sub_add_cancel] at hu
  exact hu.trans ((mul_le_mul_of_nonneg_left (add_le_add hb hp) (by positivity)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near
end
