module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Length.Direction
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Mirror.Polynomial

/-! Products and Euclidean lengths of arbitrary signed linear readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory Table.Moment

variable {I Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → ℝ} {s : ℝ} {n : ℕ}

/-- Elementary conversion from exponential moments to power moments. -/
theorem power_exp {x : ℝ} (hx : 0 ≤ x) (hn : 1 ≤ n) :
    x^n ≤ (n:ℝ)^n * Real.exp x := by
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h : x / n ≤ Real.exp (x/n) := by linarith [Real.add_one_le_exp (x / n)]
  rw [div_le_iff₀ hn₀, mul_comm] at h
  refine (pow_le_pow_left₀ hx h n).trans_eq ?_
  rw [mul_pow, ← Real.exp_natCast_mul, mul_div_cancel₀ _ hn₀.ne']

theorem Light.integral_power (h : Light μ F s) (hn : 1 ≤ n) :
    (∫ σ, |F σ|^n ∂μ) ≤ 4 * ((n:ℝ)*s)^n := by
  have hs := h.pos
  have h₀ := Screen.tame_exp_abs (tame h.bounded) s
  have hi : (∫ σ, |F σ|^n ∂μ) ≤
      ∫ σ, Real.exp (|F σ| / s) * ((n:ℝ)*s)^n ∂μ := by
    refine integral_mono ((h.bounded.abs.pow _).integrable _)
      (h₀.integrable.mul_const _) fun σ => ?_
    have h₁ := (div_le_iff₀ (pow_pos hs n)).mp (by
      rw [← div_pow]
      exact power_exp (div_nonneg (abs_nonneg (F σ)) hs.le) hn :
      |F σ|^n / s^n ≤ (n:ℝ)^n * Real.exp (|F σ| / s))
    exact h₁.trans_eq (by rw [mul_pow]; ring)
  rw [integral_mul_const] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right h.exp (by positivity))

/-- The cost of a product of scalar readings, with no independence assumption. -/
theorem light_product {U : I → Ω → ℝ} {t : I → ℝ} (h : ∀ i, Light μ (U i) (t i))
    (B : Finset I) (hn : #B ≤ n) :
    |state μ (fun σ => ∏ i ∈ B, U i σ)| ≤ ∏ i ∈ B, (4 * (n:ℝ)^2 * t i) := by
  rcases B.eq_empty_or_nonempty with rfl | hb
  · simp [state]
  have hb₀ : 1 ≤ #B := card_pos.mpr hb
  have hn₁ := hb₀.trans hn
  have hs (i) := (h i).pos
  have hp : 0 ≤ ∏ i ∈ B, t i := prod_nonneg fun i _ => (hs i).le
  let V (i : I) (σ : Ω) := Real.exp (|U i σ| / t i)
  have hv (i) : Bounded (V i) := bounded (Screen.tame_exp_abs (tame (h i).bounded) (t i))
  have h₁ : (∫ σ, |∏ i ∈ B, U i σ| ∂μ) ≤
      ∫ σ, (∑ i ∈ B, V i σ) * ((#B:ℝ)^#B * ∏ i ∈ B, t i) ∂μ := by
    refine integral_mono ((Bounded.prod B fun i => (h i).bounded).abs.integrable _)
      ((Bounded.sum B hv).integrable μ |>.mul_const _) fun σ => ?_
    obtain ⟨i, hi, hmax⟩ := exists_max_image B (fun i => |U i σ| / t i) hb
    rw [abs_prod]
    let x := |U i σ| / t i
    have hx : 0 ≤ x := div_nonneg (abs_nonneg _) (hs i).le
    calc
      _ ≤ ∏ j ∈ B, (x * t j) := prod_le_prod₀ (fun _ _ => abs_nonneg _)
        fun j hj => (div_le_iff₀ (hs j)).mp (hmax _ hj)
      _ = x^#B * ∏ j ∈ B, t j := by rw [prod_mul_distrib, prod_const]
      _ ≤ ((#B:ℝ)^#B * V i σ) * ∏ j ∈ B, t j :=
        mul_le_mul_of_nonneg_right (power_exp hx hb₀) hp
      _ ≤ _ := by
        rw [mul_comm _ (V i σ), mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (single_le_sum (f := fun j => V j σ) (fun _ _ => (Real.exp_pos _).le) hi) (by positivity)
  rw [integral_mul_const, integral_finsetSum _ fun i _ => (hv i).integrable μ] at h₁
  have he : ∑ i ∈ B, (∫ σ, V i σ ∂μ) ≤ (4*(n:ℝ))^#B := by
    refine (sum_le_card_nsmul _ _ 4 (fun i _ => (h i).exp)).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by norm_num : (0:ℝ) ≤ 4)).trans
      (le_self_pow₀ (by linarith [cast_one hn₁]) (by omega : #B ≠ 0))
  refine abs_integral_le_integral_abs.trans (h₁.trans ?_)
  refine (mul_le_mul he (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hn) #B) hp)
      (by positivity) (by positivity)).trans_eq ?_
  rw [prod_mul_distrib, prod_const, ← mul_assoc, ← mul_pow]
  congr 2
  ring

theorem light_squares [Fintype I] {U : I → Ω → ℝ} (h : ∀ i, Light μ (U i) s) (hs : 0 < s)
    (n : ℕ) : (∫ σ, squares U σ ^ n ∂μ) ≤ ((Fintype.card I:ℝ) * 8 * n * s)^(2*n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases isEmpty_or_nonempty I with hi | hi
  · simp [squares, hn.ne']
  have hn' : 1 ≤ 2*n := by omega
  have hu (i) := (h i).bounded
  have hi' (i) := ((hu i).abs.pow (2*n)).integrable μ
  have h₁ : (∫ σ, squares U σ^n ∂μ) ≤
      ∫ σ, (Fintype.card I:ℝ)^n * ∑ i, |U i σ|^(2*n) ∂μ := by
    refine integral_mono (((squares_bounded hu).pow n).integrable _)
      ((integrable_finsetSum _ fun i _ => hi' i).const_mul _) fun σ => ?_
    obtain ⟨i, hi, hmax⟩ := exists_max_image univ (fun i => U i σ ^ 2) univ_nonempty
    have he := sum_le_card_nsmul univ (fun j => U j σ ^ 2) _ hmax
    rw [nsmul_eq_mul, card_univ] at he
    refine (pow_le_pow_left₀ (squares_nonneg U σ) he n).trans ?_
    rw [mul_pow, ← pow_mul, ← (even_two_mul n).pow_abs]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => |U i σ|^(2*n))
      (fun _ _ => by positivity) hi) (by positivity)
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hi' i] at h₁
  have h₂ := sum_le_card_nsmul (univ : Finset I) _ _ fun i _ => (h i).integral_power hn'
  rw [nsmul_eq_mul, card_univ, Nat.cast_mul, Nat.cast_ofNat] at h₂
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_)
  let m := (Fintype.card I:ℝ)
  have h₃ : 1 ≤ m := cast_one (show 1 ≤ Fintype.card I from Fintype.card_pos)
  have h₄ : m^n*m*4 ≤ m^n*(m*16)^n := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((show m*4 ≤ m*16 by linarith).trans (le_self_pow₀ (by linarith) hn.ne')) (by positivity)
  rw [← mul_assoc, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h₄ (by positivity)).trans_eq ?_
  change m^n * (m*16)^n * (2*(n:ℝ)*s)^(2*n) = (m*8*(n:ℝ)*s)^(2*n)
  rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  congr 1
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
