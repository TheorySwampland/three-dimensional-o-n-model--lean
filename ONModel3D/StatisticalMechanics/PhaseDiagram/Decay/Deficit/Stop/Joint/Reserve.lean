module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Scale

/-! The ordering of the error exponents. A single smaller exponent pays for the two kinds
of screening and the block tail. The entropy budget then pays for the exterior stops. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Filter

variable {κ b b₁ b₂ : ℝ} {n : ℕ}

theorem depth_eq (κ b : ℝ) (n : ℕ) : depth κ b n = (n:ℝ) ^ (κ*b) :=
  (Real.rpow_mul (Nat.cast_nonneg n) κ b).symm

theorem depth_large (hκ : 0 < κ) (hb : 0 < b) : Tendsto (depth κ b) atTop atTop := by
  simp only [funext (depth_eq κ b)]
  exact (tendsto_rpow_atTop (mul_pos hκ hb)).comp tendsto_natCast_atTop_atTop

theorem reserve_pos (κ b : ℝ) (n : ℕ) : 0 < reserve κ b n := Real.exp_pos _

theorem reserve_sq (κ b : ℝ) (n : ℕ) : reserve κ b n ^ 2 = tiny κ b n := by
  rw [reserve,tiny,sq,← Real.exp_add]
  congr 1
  ring

theorem reserve_small (hκ : 0 < κ) (hb : 0 < b) (p : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)^p * reserve κ b n) atTop (nhds 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p/(κ*b)) (1/2) (by norm_num)).comp
    (depth_large hκ hb)
  refine h.congr' ?_
  filter_upwards with n
  have h₁ : (depth κ b n) ^ (p/(κ*b)) = (n:ℝ)^p := by
    rw [depth_eq,← Real.rpow_mul (by positivity),mul_div_cancel₀ _ (mul_pos hκ hb).ne']
  rw [Function.comp_apply,reserve,h₁]
  congr 2
  ring

theorem reserve_tendsto (hκ : 0 < κ) (hb : 0 < b) :
    Tendsto (reserve κ b) atTop (nhds 0) := by
  simpa only [Real.rpow_zero,one_mul] using reserve_small hκ hb 0

theorem tiny_small (hκ : 0 < κ) (hb : 0 < b) (p : ℝ) :
    ∀ᶠ n : ℕ in atTop, tiny κ b n ≤ (n:ℝ)^(-p) := by
  filter_upwards [eventually_ge_atTop 1,(reserve_small hκ hb p).eventually_le_const one_pos,
    (reserve_tendsto hκ hb).eventually_le_const one_pos] with n hn h₁ h₂
  have h₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [← reserve_sq,Real.rpow_neg h₀.le,← one_div,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_left (sq_le (reserve_pos κ b n).le h₂) (by positivity)).trans h₁

/-- A stronger stretched exponential pays any fixed constant times the weaker one. -/
theorem exp_payment {a d c : ℝ} (hd : 0 < d) (ha : d < a) (hc : 0 < c) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * Real.exp (-(c * (n:ℝ)^a)) ≤ Real.exp (-((n:ℝ)^d)) := by
  have h₁ : Tendsto (fun n : ℕ => (n:ℝ)^d) atTop atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun n : ℕ => (n:ℝ)^(a-d)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,h₁.eventually_ge_atTop C,
    h₂.eventually_ge_atTop (2/c)] with n hn h₃ h₄
  have h₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h₅ : 2 * (n:ℝ)^d ≤ c * (n:ℝ)^a := by
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp h₄)
      (Real.rpow_nonneg h₀.le d)
    rw [mul_comm _ c,mul_assoc,← Real.rpow_add h₀,sub_add_cancel] at h
    exact h
  have h₆ : C ≤ Real.exp ((n:ℝ)^d) := by linarith [Real.add_one_le_exp ((n:ℝ)^d)]
  refine (mul_le_mul_of_nonneg_right h₆ (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

theorem tiny_payment (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b < b₁) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * tiny κ b₁ n ≤ tiny κ b n := by
  have h := exp_payment (mul_pos hκ hb) (mul_lt_mul_of_pos_left hb₁ hκ) one_pos C
  simpa only [one_mul,tiny,depth_eq] using h

theorem pay_tests (N : ℕ+) (hκ : 0 < κ) (hb : 0 < b) (hsmall : κ*b < 1)
    (hb₁ : b < b₁) (hb₂ : b < b₂) :
    ∀ᶠ n : ℕ in atTop, 2 * N * Real.exp (-(n/(2*N:ℝ))) +
      2 * (tiny κ b₁ n + tiny κ b₂ n) ≤ tiny κ b n := by
  have hN : (0:ℝ) < N := by exact_mod_cast N.pos
  have h₁ := exp_payment (mul_pos hκ hb) hsmall (by positivity : (0:ℝ) < 1/(2*N:ℝ))
    (6 * (N:ℝ))
  filter_upwards [h₁,tiny_payment hκ hb hb₁ 6,tiny_payment hκ hb hb₂ 6] with n h₁ h₂ h₃
  rw [Real.rpow_one,one_div,← div_eq_inv_mul,← depth_eq] at h₁
  change _ ≤ tiny κ b n at h₁
  linarith

theorem cost_exterior (κ b : ℝ) (n : ℕ) :
    (8 + 2/reserve κ b n) * tiny κ b n ≤ 10 * reserve κ b n := by
  have hp := reserve_pos κ b n
  have h₁ : reserve κ b n ≤ 1 := Real.exp_le_one_iff.mpr (by
    have h₀ : 0 ≤ depth κ b n := by rw [depth_eq]; positivity
    linarith)
  rw [← reserve_sq,add_mul,sq,← mul_assoc (2 / reserve κ b n),div_mul_cancel₀ _ hp.ne']
  nlinarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
