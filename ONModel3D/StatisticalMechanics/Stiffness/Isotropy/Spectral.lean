module

public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Abel

/-! An integrable function on the circle whose cosine coefficients of positive
order form one positive Hankel form satisfies the three-point inequality for
difference quotients in the cosine. No assumption is made on the constant
coefficient or on the sign of the spectral variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open Filter MeasureTheory Set Real
open scoped Topology

/-- The cosine coefficients of positive order, without the common factor. -/
def coefficient (f : ℝ → ℝ) (n : ℕ) : ℝ := ∫ φ in Icc (-π) π, f φ * Real.cos ((n + 1) * φ)

/-- The difference quotient of the even part in the variable `cos`. -/
def cosSlope (f : ℝ → ℝ) (b y : ℝ) : ℝ :=
  (f y + f (-y) - (f b + f (-b))) / (Real.cos y - Real.cos b)

variable {f : ℝ → ℝ}

private theorem integrable_cos (hf : IntegrableOn f (Icc (-π) π)) (n : ℕ) :
    IntegrableOn (fun φ => f φ * Real.cos ((n + 1) * φ)) (Icc (-π) π) :=
  hf.mul_bdd (c := 1) (by fun_prop) (.of_forall fun φ => Real.abs_cos_le_one _)

private theorem coefficient_bound (hf : IntegrableOn f (Icc (-π) π)) (n : ℕ) :
    (∫ φ in Icc (-π) π, ‖f φ * Real.cos ((n + 1) * φ)‖) ≤ ∫ φ in Icc (-π) π, ‖f φ‖ := by
  refine integral_mono (integrable_cos hf n).norm hf.norm fun φ => ?_
  dsimp only
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

private theorem hasSum_even (hf : IntegrableOn f (Icc (-π) π)) {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1)
    (θ : ℝ) : HasSum (fun n : ℕ => 2 * (r^n * Real.cos ((n + 1) * θ) * coefficient f n))
      (∫ φ in Icc (-π) π, (mode r (Real.cos (θ - φ)) + mode r (Real.cos (-θ - φ))) * f φ) := by
  let F (n : ℕ) (φ : ℝ) := 2 * (r^n * Real.cos ((n + 1) * θ)) * (f φ * Real.cos ((n + 1) * φ))
  have hi (n : ℕ) : Integrable (F n) (volume.restrict (Icc (-π) π)) :=
    (integrable_cos hf n).const_mul _
  have hs : Summable fun n => ∫ φ in Icc (-π) π, ‖F n φ‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one h₀ h₁).mul_left (2 * ∫ φ in Icc (-π) π, ‖f φ‖))
    have hn (φ : ℝ) : ‖F n φ‖ = ‖2 * (r^n * Real.cos ((n + 1) * θ))‖ *
        ‖f φ * Real.cos ((n + 1) * φ)‖ := norm_mul _ _
    simp only [hn, integral_const_mul]
    have hc : ‖2 * (r^n * Real.cos ((n + 1) * θ))‖ ≤ 2 * r^n := by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg h₀ n), Real.norm_two]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg h₀ n)
        (Real.abs_cos_le_one _)) zero_le_two
    refine (mul_le_mul hc (coefficient_bound hf n) (integral_nonneg fun _ => norm_nonneg _)
      (by positivity)).trans_eq ?_
    ring
  have h := hasSum_integral_of_summable_integral_norm hi hs
  have he : (fun n => ∫ φ in Icc (-π) π, F n φ) =
      fun n : ℕ => 2 * (r^n * Real.cos ((n + 1) * θ) * coefficient f n) := by
    funext n
    simp only [F, integral_const_mul, coefficient]
    ring
  rw [he] at h
  convert h using 1
  refine integral_congr_ae (.of_forall fun φ => ?_)
  have ha : |r| < 1 := by rwa [abs_of_nonneg h₀]
  refine (((hasSum_mode ha (θ - φ)).add (hasSum_mode ha (-θ - φ))).mul_right (f φ)).tsum_eq.symm.trans
    (tsum_congr fun n => ?_)
  simp only [F]
  rw [show ((n:ℝ) + 1) * (θ - φ) = (n + 1) * θ - (n + 1) * φ by ring,
    show ((n:ℝ) + 1) * (-θ - φ) = -((n + 1) * θ + (n + 1) * φ) by ring, Real.cos_neg,
    Real.cos_sub, Real.cos_add]
  ring

private theorem hasSum_mixture (μ : FiniteMeasure (Icc (0:ℝ) 1)) {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1)
    (θ : ℝ) : HasSum (fun n : ℕ => r^n * Real.cos ((n + 1) * θ) *
      ∫ t, (2 * (t:ℝ) - 1)^n ∂μ.toMeasure)
      (∫ t, mode (r * (2 * (t:ℝ) - 1)) (Real.cos θ) ∂μ.toMeasure) := by
  let F (n : ℕ) (t : Icc (0:ℝ) 1) := r^n * Real.cos ((n + 1) * θ) * (2 * (t:ℝ) - 1)^n
  have ht (t : Icc (0:ℝ) 1) : |2 * (t:ℝ) - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
  have hi (n : ℕ) : Integrable (F n) μ.toMeasure :=
    (by fun_prop : Continuous (F n)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb (n : ℕ) (t : Icc (0:ℝ) 1) : ‖F n t‖ ≤ r^n := by
    simp only [F, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg h₀]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (ht t)) |>.trans
      (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
  have hs : Summable fun n => ∫ t, ‖F n t‖ ∂μ.toMeasure := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one h₀ h₁).mul_left (μ.toMeasure.real univ))
    refine (integral_mono (hi n).norm (integrable_const (r^n)) (hb n)).trans_eq ?_
    rw [integral_const, smul_eq_mul]
  have h := hasSum_integral_of_summable_integral_norm hi hs
  simp only [F, integral_const_mul] at h
  convert h using 1
  refine integral_congr_ae (.of_forall fun t => ?_)
  have ha : |r * (2 * (t:ℝ) - 1)| < 1 := by
    rw [abs_mul, abs_of_nonneg h₀]
    exact (mul_le_of_le_one_right h₀ (ht t)).trans_lt h₁
  refine (hasSum_mode ha θ).tsum_eq.symm.trans (tsum_congr fun n => ?_)
  rw [mul_pow]
  ring

private theorem abel_pair (hf : IntegrableOn f (Icc (-π) π)) (μ : FiniteMeasure (Icc (0:ℝ) 1))
    (hμ : ∀ n : ℕ, (∫ t, (2 * (t:ℝ) - 1)^n ∂μ.toMeasure) = coefficient f n)
    {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) (θ : ℝ) :
    abel f r θ + abel f r (-θ) = π⁻¹ * (∫ φ in Icc (-π) π, f φ) +
      2 * r * π⁻¹ * ∫ t, mode (r * (2 * (t:ℝ) - 1)) (Real.cos θ) ∂μ.toMeasure := by
  have ha : |r| < 1 := by rwa [abs_of_nonneg h₀]
  have hm (θ : ℝ) : Continuous fun φ => mode r (Real.cos (θ - φ)) := by
    unfold mode
    refine (by fun_prop : Continuous _).div (by unfold denom; fun_prop) fun φ => ?_
    exact (denom_pos ha (Real.abs_cos_le_one _)).ne'
  have hp (θ : ℝ) : IntegrableOn (fun φ => mode r (Real.cos (θ - φ)) * f φ) (Icc (-π) π) :=
    hf.continuousOn_mul (hm θ).continuousOn isCompact_Icc
  have hab (θ : ℝ) : abel f r θ = (2 * π)⁻¹ * (∫ φ in Icc (-π) π, f φ) +
      r * π⁻¹ * ∫ φ in Icc (-π) π, mode r (Real.cos (θ - φ)) * f φ := by
    rw [abel, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hf.const_mul _) ((hp θ).const_mul _)]
    refine integral_congr_ae (.of_forall fun φ => ?_)
    dsimp only
    rw [poisson_eq r _ h₀ h₁]
    field_simp
  have he : (∫ φ in Icc (-π) π, mode r (Real.cos (θ - φ)) * f φ) +
      (∫ φ in Icc (-π) π, mode r (Real.cos (-θ - φ)) * f φ) =
        2 * ∫ t, mode (r * (2 * (t:ℝ) - 1)) (Real.cos θ) ∂μ.toMeasure := by
    rw [← integral_add (hp θ) (hp (-θ))]
    simp only [← add_mul]
    refine (hasSum_even hf h₀ h₁ θ).unique ?_
    simpa only [hμ] using (hasSum_mixture μ h₀ h₁ θ).mul_left 2
  rw [hab, hab, mul_inv]
  linear_combination r * π⁻¹ * he

/-- Convexity data of the cosine difference quotient at points of continuity. -/
theorem cosSlope_three (hf : IntegrableOn f (Icc (-π) π)) (hh : HankelForm (coefficient f))
    {b : ℝ} (hb : b ∈ Ico 0 π) (hcb : ContinuousAt f b ∧ ContinuousAt f (-b)) :
    (∀ y ∈ Ico 0 b, ContinuousAt f y → ContinuousAt f (-y) → 0 ≤ cosSlope f b y) ∧
    ∀ a x c, 0 ≤ a → a < x → x < c → c < b →
      (∀ y ∈ ({a, x, c} : Set ℝ), ContinuousAt f y ∧ ContinuousAt f (-y)) →
      cosSlope f b x * ((Real.cos x - Real.cos c) * cosSlope f b c +
        (Real.cos a - Real.cos x) * cosSlope f b a) ≤
          (Real.cos a - Real.cos c) * (cosSlope f b a * cosSlope f b c) := by
  obtain ⟨μ, hμ⟩ := exists_signed_moments hh ⟨_, fun n =>
    (norm_integral_le_integral_norm _).trans (coefficient_bound hf n)⟩
  let η (r : ℝ) (t : Icc (0:ℝ) 1) := r * (2 * (t:ℝ) - 1)
  let S (r y : ℝ) := 2 * r * π⁻¹ * mixture μ.toMeasure (η r) (Real.cos b) (Real.cos y)
  have hη {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) (t : Icc (0:ℝ) 1) : |η r t| < 1 := by
    rw [abs_mul, abs_of_nonneg h₀]
    refine (mul_le_of_le_one_right h₀ ?_).trans_lt h₁
    exact abs_le.mpr ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
  have hc (r : ℝ) : Continuous (η r) := by unfold η; fun_prop
  have he : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ico (0:ℝ) 1 := Ico_mem_nhdsLT one_pos
  have hm {y : ℝ} (hy : y ∈ Ico 0 π) : y ∈ Ioo (-π) π ∧ -y ∈ Ioo (-π) π :=
    ⟨⟨by linarith [hy.1, pi_pos], hy.2⟩, ⟨by linarith [hy.2], by linarith [hy.1, pi_pos]⟩⟩
  have hl {y : ℝ} (hy : y ∈ Ico 0 b) (h₁ : ContinuousAt f y) (h₂ : ContinuousAt f (-y)) :
      Tendsto (fun r => S r y) (𝓝[<] 1) (𝓝 (cosSlope f b y)) := by
    have hy' : y ∈ Ico 0 π := ⟨hy.1, hy.2.trans hb.2⟩
    have hd : Real.cos y - Real.cos b ≠ 0 := (sub_pos.mpr
      (Real.strictAntiOn_cos ⟨hy.1, hy'.2.le⟩ ⟨hb.1, hb.2.le⟩ hy.2)).ne'
    refine ((((tendsto_abel hf (hm hy').1 h₁).add (tendsto_abel hf (hm hy').2 h₂)).sub
      ((tendsto_abel hf (hm hb).1 hcb.1).add (tendsto_abel hf (hm hb).2 hcb.2))).div_const _).congr' ?_
    filter_upwards [he] with r hr
    rw [abel_pair hf μ hμ hr.1 hr.2, abel_pair hf μ hμ hr.1 hr.2, div_eq_iff hd]
    have := integral_mode_sub μ.toMeasure (hc r) (hη hr.1 hr.2) (Real.abs_cos_le_one b)
      (Real.abs_cos_le_one y)
    linear_combination 2 * r * π⁻¹ * this
  refine ⟨fun y hy h₁ h₂ => ge_of_tendsto (hl hy h₁ h₂) (he.mono fun r hr => ?_), ?_⟩
  · have := mixture_nonneg μ.toMeasure (hη hr.1 hr.2) (Real.abs_cos_le_one b) (Real.abs_cos_le_one y)
    have := hr.1
    positivity
  · intro a x c ha hax hxc hcb' hy
    have la := hl ⟨ha, by linarith⟩ (hy a (by simp)).1 (hy a (by simp)).2
    have lx := hl ⟨by linarith, by linarith⟩ (hy x (by simp)).1 (hy x (by simp)).2
    have lc := hl ⟨by linarith, hcb'⟩ (hy c (by simp)).1 (hy c (by simp)).2
    refine le_of_tendsto_of_tendsto
      (lx.mul ((lc.const_mul _).add (la.const_mul _))) ((la.mul lc).const_mul _)
      (he.mono fun r hr => ?_)
    have hmono {y z : ℝ} (h₀ : 0 ≤ y) (h₁ : y < z) (h₂ : z < b) : Real.cos z ≤ Real.cos y :=
      Real.antitoneOn_cos ⟨h₀, by linarith [hb.2]⟩ ⟨by linarith, by linarith [hb.2]⟩ h₁.le
    have := mixture_three μ.toMeasure (hc r) (hη hr.1 hr.2) (Real.abs_cos_le_one b)
      (Real.abs_cos_le_one a) (Real.abs_cos_le_one x) (Real.abs_cos_le_one c)
      (hmono ha hax (by linarith)) (hmono (by linarith) hxc hcb')
    have := mul_le_mul_of_nonneg_left this (sq_nonneg (2 * r * π⁻¹))
    simp only [S]
    linear_combination this

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
