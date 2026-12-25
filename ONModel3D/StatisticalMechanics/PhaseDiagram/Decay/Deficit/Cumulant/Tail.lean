module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Size

/-! The tails of functions with exponential moments, and the means of products of functions with
given sizes, lemma 2 of research/phase-diagram/work/deficit-merge.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant

open MeasureTheory Finset

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → ℝ}
  {D : ℕ} {H : ℝ}

theorem geometric_exp_le (k : ℕ) : (1 + k) * (1/3 : ℝ) ^ k ≤ 2 * Real.exp (-k/2) := by
  have h1 : (1/3 : ℝ) ^ k ≤ Real.exp (-k) := by
    rw [show -(k:ℝ) = k * (-1) by ring, Real.exp_natCast_mul, Real.exp_neg]
    refine pow_le_pow_left₀ (by norm_num) ?_ k
    rw [one_div]
    exact inv_anti₀ (Real.exp_pos 1) Real.exp_one_lt_three.le
  have h2 : 1 + (k:ℝ) ≤ 2 * Real.exp (k/2) := by
    have := Real.add_one_le_exp ((k:ℝ)/2); linarith
  calc (1 + k) * (1/3 : ℝ) ^ k ≤ 2 * Real.exp (k/2) * Real.exp (-k) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = 2 * Real.exp (-k/2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The part of a function above the cut. -/
theorem Mom.excess (h : Mom μ H F) (hF : Tame F) (hH : 0 < H) (hD : 2 ≤ D) {k : ℕ} {τ : ℝ}
    (hk : (1 + k) * D * 3 ≤ τ) :
    Size μ D (2 * D * H * Real.exp (-k/2)) fun ω => F ω - Cumulant.clip (τ * H) F ω := by
  have hD0 : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hτ : 0 < τ := lt_of_lt_of_le (by positivity) hk
  have hT : 0 < τ * H := by positivity
  have ht : Tame fun ω => F ω - Cumulant.clip (τ * H) F ω := hF.sub (hF.clip _)
  have small (ω : Ω) (hω : |F ω| ≤ τ * H) : F ω - Cumulant.clip (τ * H) F ω = 0 := by
    have := abs_le.1 hω
    rw [Cumulant.clip, min_eq_left this.2, max_eq_right this.1, sub_self]
  have le (ω : Ω) : |F ω - Cumulant.clip (τ * H) F ω| ≤ |F ω| := by
    by_cases hω : |F ω| ≤ τ * H
    · rw [small ω hω, abs_zero]; exact abs_nonneg _
    · rw [Cumulant.clip]
      rcases le_total 0 (F ω) with h0 | h0
      · rw [abs_of_nonneg h0] at hω ⊢
        rw [min_eq_right (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_nonpos h0] at hω ⊢
        rw [min_eq_left (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
        linarith
  intro p h1 hp
  rcases k.eq_zero_or_pos with rfl | hk0
  · refine (moment_mono ht hF le p).trans ((h.size hF hH.le hD p h1 hp).trans ?_)
    refine pow_le_pow_left₀ (by positivity) ?_ p
    have : 0 < D * H := by positivity
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.exp_zero]
    linarith
  have point (ω : Ω) : |F ω - Cumulant.clip (τ * H) F ω| ^ p ≤ |F ω| ^ (p + p*k) * ((τ * H) ^ (p*k))⁻¹ := by
    by_cases hω : |F ω| ≤ τ * H
    · rw [small ω hω, abs_zero, zero_pow (by omega)]; positivity
    · refine (pow_le_pow_left₀ (abs_nonneg _) (le ω) p).trans ?_
      rw [pow_add, mul_assoc]
      refine le_mul_of_one_le_right (by positivity) ?_
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      exact pow_le_pow_left₀ hT.le (by linarith) _
  refine (integral_mono (ht.abs.pow p).integrable
    ((hF.abs.pow _).mul (.const _)).integrable point).trans ?_
  rw [integral_mul_const]
  have h2 := h (p + p*k) (by nlinarith)
  have ek : ((p + p*k : ℕ) : ℝ) = p * (1 + k) := by push_cast; ring
  rw [ek] at h2
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
  have e : (p * (1 + k) * H) ^ (p + p*k) * ((τ * H) ^ (p*k))⁻¹ =
      (p * H * ((1 + k) * (p * (1 + k) / τ) ^ k)) ^ p := by
    rw [← mul_div_mul_right (p * (1 + k) : ℝ) τ hH.ne', show p * H * ((1 + k) *
        (p * (1 + k) * H / (τ * H)) ^ k) = p * (1 + k) * H * (p * (1 + k) * H / (τ * H)) ^ k by ring,
      mul_pow _ _ p, ← pow_mul, div_pow, mul_comm k p, pow_add, mul_assoc, div_eq_mul_inv]
  rw [e]
  refine pow_le_pow_left₀ (by positivity) ?_ p
  have h3 : p * (1 + k) / τ ≤ 1/3 := by
    rw [div_le_iff₀ hτ]
    have : (p:ℝ) * (1 + k) ≤ D * (1 + k) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity)
    linarith
  calc p * H * ((1 + k) * (p * (1 + k) / τ) ^ k) ≤ D * H * ((1 + k) * (1/3) ^ k) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) hH.le) ?_
          (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 k) (by positivity)
    _ ≤ D * H * (2 * Real.exp (-k/2)) := mul_le_mul_of_nonneg_left (geometric_exp_le k) (by positivity)
    _ = _ := by ring

/-- Lemma 2: the error of the centred cut. -/
theorem Mom.tail (h : Mom μ H F) (hF : Tame F) (h0 : ∫ ω, F ω ∂μ = 0) (hH : 0 < H) (hD : 2 ≤ D)
    {k : ℕ} {τ : ℝ} (hk : (1 + k) * D * 3 ≤ τ) :
    Size μ D (4 * D * H * Real.exp (-k/2)) fun ω => F ω - Cumulant.centre μ (Cumulant.clip (τ * H) F) ω := by
  have ht : Tame fun ω => F ω - Cumulant.clip (τ * H) F ω := hF.sub (hF.clip _)
  have e : (fun ω => F ω - Cumulant.centre μ (Cumulant.clip (τ * H) F) ω) =
      Cumulant.centre μ fun ω => F ω - Cumulant.clip (τ * H) F ω := by
    ext ω
    rw [Cumulant.centre, Cumulant.centre, integral_sub hF.integrable (hF.clip _).integrable, h0]
    ring
  rw [e, show 4 * D * H * Real.exp (-k/2) = 2 * (2 * D * H * Real.exp (-k/2)) by ring]
  exact (h.excess hF hH hD hk).centre ht

variable {ι : Type*}

/-- The mean of a product, by the inequality of the means. -/
theorem mean_prod (s : Finset ι) {G : ι → Ω → ℝ} {H : ι → ℝ} (hD : #s ≤ D)
    (hG : ∀ i ∈ s, Tame (G i)) (hH : ∀ i ∈ s, 0 < H i) (h : ∀ i ∈ s, Size μ D (H i) (G i)) :
    ∫ ω, ∏ i ∈ s, |G i ω| ∂μ ≤ ∏ i ∈ s, H i := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hn : #s ≠ 0 := card_ne_zero.2 hs
  have hn0 : (0:ℝ) < #s := by exact_mod_cast hs.card_pos
  have point (ω : Ω) : ∏ i ∈ s, |G i ω| ≤
      (∏ i ∈ s, H i) * ∑ i ∈ s, (#s:ℝ)⁻¹ * (|G i ω| ^ #s * (H i ^ #s)⁻¹) := by
    have h1 := Real.geom_mean_le_arith_mean_weighted s (fun _ => (#s:ℝ)⁻¹)
      (fun i => (|G i ω| / H i) ^ #s) (fun _ _ => by positivity) (by simp [hn])
      fun i hi => pow_nonneg (div_nonneg (abs_nonneg _) (hH i hi).le) _
    have h2 : ∏ i ∈ s, ((|G i ω| / H i) ^ #s) ^ ((#s:ℝ)⁻¹) = ∏ i ∈ s, |G i ω| / H i :=
      prod_congr rfl fun i hi =>
        Real.pow_rpow_inv_natCast (div_nonneg (abs_nonneg _) (hH i hi).le) hn
    rw [h2, prod_div_distrib, div_le_iff₀ (prod_pos hH), mul_comm] at h1
    simpa only [div_eq_mul_inv, mul_pow, inv_pow] using h1
  have ht (i) (hi : i ∈ s) : Tame fun ω => (#s:ℝ)⁻¹ * (|G i ω| ^ #s * (H i ^ #s)⁻¹) :=
    (Tame.const _).mul (((hG i hi).abs.pow _).mul (.const _))
  refine (integral_mono (Tame.prod s fun i hi => (hG i hi).abs).integrable
    ((Tame.const _).mul (Tame.sum s ht)).integrable point).trans ?_
  rw [integral_const_mul, integral_finsetSum s fun i hi => (ht i hi).integrable]
  refine mul_le_of_le_one_right (prod_nonneg fun i hi => (hH i hi).le) ?_
  calc ∑ i ∈ s, ∫ ω, (#s:ℝ)⁻¹ * (|G i ω| ^ #s * (H i ^ #s)⁻¹) ∂μ ≤ ∑ _i ∈ s, (#s:ℝ)⁻¹ := by
        refine sum_le_sum fun i hi => ?_
        rw [integral_const_mul, integral_mul_const, ← div_eq_mul_inv]
        refine mul_le_of_le_one_right (by positivity) ?_
        exact div_le_one_of_le₀ (h i hi _ hs.card_pos hD) (pow_nonneg (hH i hi).le _)
    _ = 1 := by simp [hn]

theorem mean_prod_sq (s : Finset ι) {G : ι → Ω → ℝ} {H : ι → ℝ} (hD : 2 * #s ≤ D)
    (hG : ∀ i ∈ s, Tame (G i)) (hH : ∀ i ∈ s, 0 < H i) (h : ∀ i ∈ s, Size μ D (H i) (G i)) :
    ∫ ω, (∏ i ∈ s, |G i ω|) ^ 2 ∂μ ≤ (∏ i ∈ s, H i) ^ 2 := by
  have h1 := mean_prod (μ := μ) (D := #s) s (G := fun i ω => |G i ω| ^ 2) (H := fun i => H i ^ 2)
    le_rfl (fun i hi => (hG i hi).abs.pow 2) (fun i hi => pow_pos (hH i hi) 2)
    fun i hi p h1 hp => by
      simp only [abs_pow, abs_abs, ← pow_mul]
      exact h i hi (2*p) (by omega) (by omega)
  simpa only [abs_pow, abs_abs, prod_pow] using h1

/-- The mean of a product with one factor which has a second moment only. -/
theorem mean_prod_extra (s : Finset ι) {G : ι → Ω → ℝ} {H : ι → ℝ} (hD : 2 * #s ≤ D)
    (hG : ∀ i ∈ s, Tame (G i)) (hH : ∀ i ∈ s, 0 < H i) (h : ∀ i ∈ s, Size μ D (H i) (G i))
    {Z : Ω → ℝ} (hZ : Tame Z) (hZ2 : ∫ ω, Z ω ^ 2 ∂μ ≤ 1) :
    ∫ ω, |Z ω| * ∏ i ∈ s, |G i ω| ∂μ ≤ ∏ i ∈ s, H i := by
  set A := ∏ i ∈ s, H i
  have hA : 0 < A := prod_pos hH
  have hP : Tame fun ω => ∏ i ∈ s, |G i ω| := Tame.prod s fun i hi => (hG i hi).abs
  have point (ω : Ω) : |Z ω| * ∏ i ∈ s, |G i ω| ≤
      A/2 * Z ω ^ 2 + (2*A)⁻¹ * (∏ i ∈ s, |G i ω|) ^ 2 := by
    rw [← sq_abs (Z ω), ← sub_nonneg]
    have : A/2 * |Z ω| ^ 2 + (2*A)⁻¹ * (∏ i ∈ s, |G i ω|) ^ 2 - |Z ω| * ∏ i ∈ s, |G i ω| =
        (2*A)⁻¹ * (A * |Z ω| - ∏ i ∈ s, |G i ω|) ^ 2 := by field_simp; ring
    rw [this]; positivity
  refine (integral_mono (hZ.abs.mul hP).integrable
    (((Tame.const _).mul (hZ.pow 2)).add ((Tame.const _).mul (hP.pow 2))).integrable point).trans ?_
  rw [integral_add ((Tame.const _).mul (hZ.pow 2)).integrable
    ((Tame.const _).mul (hP.pow 2)).integrable, integral_const_mul, integral_const_mul]
  have h1 := mean_prod_sq (μ := μ) s hD hG hH h
  calc _ ≤ A/2 * 1 + (2*A)⁻¹ * A^2 := add_le_add (mul_le_mul_of_nonneg_left hZ2 (by positivity))
        (mul_le_mul_of_nonneg_left h1 (by positivity))
    _ = A := by field_simp; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant
end
