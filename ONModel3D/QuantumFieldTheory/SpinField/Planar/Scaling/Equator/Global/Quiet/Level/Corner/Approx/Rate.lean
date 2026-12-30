module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Approx.Operator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On the subsequence of preparation costs indexed by powers of 64,
the norm errors decay at least as fast as powers of 1/32. Consecutive
differences then have entropy budgets of order (1/16)ⁿ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Approx

open Filter MeasureTheory Set
open Level.Relative
open Corner.Mix
open Read.Mix (direction norm_direction direction_unit direction_smul direction_tendsto expect_smul)
open Corner.Linear (cost FiniteAt Supported Recovers relative_spectral direction_read recovers)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N A B F P Q Z : VonNeumannAlgebra H} {x y z u v Ω : H} {p q s t C D : ℝ}
    {Y V : H →L[ℂ] H}

/-- Preparation with a logarithmic loss in the norm error. -/
def Rate (M : VonNeumannAlgebra H) (x Ω : H) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    ∃ Y ∈ M.commutant, ‖Y‖ ≤ Real.exp (C*k) ∧ ‖x - Y Ω‖ ≤ C * (1 + Real.log k)/k

private theorem subsequence (h : Rate M x Ω) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∃ Y : ℕ → H →L[ℂ] H,
      (∀ n, Y n ∈ M.commutant) ∧ (∀ n, ‖Y n‖ ≤ Real.exp (C*64^n)) ∧
      ∀ n, ‖x - Y n Ω‖ ≤ A * (1/32)^n := by
  obtain ⟨C,hC,hr⟩ := h
  choose Y hY hh he using fun n : ℕ => hr (64^n) (one_le_pow₀ (by decide))
  have hl : 0 < Real.log 64 := Real.log_pos (by norm_num)
  refine ⟨C*(1+Real.log 64),C,by positivity,hC,Y,hY,fun n => ?_,fun n => ?_⟩
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using hh n
  refine (he n).trans ?_
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,div_le_iff₀ (by positivity : 0 < (64:ℝ)^n),
    mul_assoc _ ((1/32)^n),← mul_pow,show (1:ℝ)/32*64 = 2 by norm_num,mul_assoc C]
  have h₁ : 1 ≤ (2:ℝ)^n := one_le_pow₀ one_le_two
  have hn : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (show n < 2^n from Nat.lt_two_pow_self).le
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  linarith only [h₁,mul_le_mul_of_nonneg_right hn hl.le]

private theorem increment_bound (n : ℕ) (hC : 0 < C) (hD : 0 < D)
    (hΩ : ‖Ω‖ = 1) (hY : Y ∈ M.commutant)
    (hy : ‖Y‖ ≤ Real.exp (C * 64^n)) (hv : ‖Y Ω‖ ≤ D * (1/32)^n) :
    budget M (Y Ω) Ω ≤ ((2*C+1)*D^2+2*D)*(1/16)^n := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have hk : 1 ≤ (64:ℝ)^n := one_le_pow₀ (by norm_num)
  have he : 2*(C*64^n)+1 ≤ (2*C+1)*64^n := by linarith only [hk]
  have hp : (0:ℝ) < 2*(C*64^n)+1 := by positivity
  have hu : ((1:ℝ)/32)^n ≤ (1/16)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  refine (prepared_bound hΩ hY hy).trans ?_
  rw [add_mul _ (2*D)]
  refine add_le_add ((mul_le_mul he hh (sq_nonneg _) (hp.le.trans he)).trans_eq ?_) ?_
  · rw [mul_pow,← pow_mul,mul_comm n, pow_mul,← mul_assoc,mul_right_comm _ (64^n),
      mul_assoc,← mul_pow]
    norm_num
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hu hD.le)) zero_le_two

theorem Rate.sequence (h : Rate M x Ω) (hΩ : ‖Ω‖ = 1) :
    ∃ D : ℝ, 0 < D ∧ ∃ Y : ℕ → H →L[ℂ] H, (∀ n, Y n ∈ M.commutant) ∧
      Tendsto (fun n => Y n Ω) atTop (𝓝 x) ∧
      ∀ n, budget M ((Y (n+1) - Y n) Ω) Ω ≤ D * (1/16)^n := by
  obtain ⟨A,C,ha,hc,Y,hY,hh,he⟩ := subsequence h
  let K := 64*C+1
  have hK : 0 < K := by unfold K; positivity
  refine ⟨(2*K+1)*(2*A)^2+2*(2*A),by positivity,Y,hY,?_,fun n => ?_⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/32) (by norm_num)).const_mul A
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => dist_nonneg) fun n => by rw [dist_comm,dist_eq_norm]; exact he n
  refine increment_bound n hK (mul_pos two_pos ha) hΩ (sub_mem (hY _) (hY _)) ?_ ?_
  · have h₁ : C*64^n ≤ C*64^(n+1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) (by norm_num)) hc.le
    have h₂ : 2 ≤ Real.exp (64^n) := by
      linarith only [Real.add_one_le_exp (64^n),show 1 ≤ (64:ℝ)^n from one_le_pow₀ (by norm_num)]
    have h₃ := (hh n).trans (Real.exp_le_exp.mpr h₁)
    refine (norm_sub_le ..).trans ((add_le_add (hh _) h₃).trans ?_)
    rw [← mul_two,show K * 64^n = C*64^(n+1)+64^n by unfold K; ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le
  · rw [sub_apply,← dist_eq_norm]
    refine (dist_triangle _ x _).trans ?_
    rw [dist_comm _ x,dist_eq_norm,dist_eq_norm]
    refine (add_le_add (he _) (he _)).trans ?_
    rw [pow_succ]
    linarith only [show 0 ≤ A * (1/32)^n by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Approx
