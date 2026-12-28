module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Finite

/-!
# A net for a pair of variables with a bounded joint density

Let the joint law be at most C times a product law. The functions of the
second variable bounded by one have a finite net for the pairing with
square integrable functions of the first. The marginals may have small
densities, since a bounded function has an image bounded by them.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net

open MeasureTheory Filter
open scoped ENNReal

variable {W A : Type} [MeasurableSpace W] [MeasurableSpace A]

/-- A bounded version of the joint density. -/
theorem exists_density {J : Measure (W × A)} {μ : Measure W} {ρ : Measure A}
    [IsProbabilityMeasure J] [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] {C : ℝ}
    (hC : 0 ≤ C) (h : J ≤ ENNReal.ofReal C • μ.prod ρ) :
    ∃ ψ : W × A → ℝ, IsKernel ψ C ∧ (∀ z, 0 ≤ ψ z) ∧
      J = (μ.prod ρ).withDensity fun z => ENNReal.ofReal (ψ z) := by
  let d := J.rnDeriv (μ.prod ρ)
  have hac : J ≪ μ.prod ρ := (Measure.absolutelyContinuous_of_le h).trans
    (Measure.smul_absolutelyContinuous)
  have hd : ∀ᵐ z ∂μ.prod ρ, d z ≤ ENNReal.ofReal C := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun s hs _ => ?_
    rw [Measure.setLIntegral_rnDeriv hac, setLIntegral_const]
    have := h s
    rwa [smul_apply, smul_eq_mul] at this
  let ψ (z : W × A) : ℝ := min C (d z).toReal
  have hψ₀ (z : W × A) : 0 ≤ ψ z := le_min hC ENNReal.toReal_nonneg
  refine ⟨ψ, ⟨measurable_const.min (Measure.measurable_rnDeriv _ _).ennreal_toReal,
    fun z => ?_⟩, hψ₀, ?_⟩
  · rw [abs_of_nonneg (hψ₀ z)]
    exact min_le_left _ _
  · rw [← Measure.withDensity_rnDeriv_eq _ _ hac]
    refine withDensity_congr_ae ?_
    filter_upwards [hd] with z hz
    have hf : d z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz
    have ht : (d z).toReal ≤ C := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
      rwa [ENNReal.toReal_ofReal hC] at this
    simp only [ψ, min_eq_right ht, ENNReal.ofReal_toReal hf]
    rfl

private theorem integral_density {μ : Measure W} {ρ : Measure A} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρ] {ψ : W × A → ℝ} {C : ℝ} (hψ : IsKernel ψ C) (h₀ : ∀ z, 0 ≤ ψ z)
    {F : W × A → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ z, |F z| ≤ M) :
    ∫ z, F z ∂(μ.prod ρ).withDensity (fun z => ENNReal.ofReal (ψ z)) =
      ∫ w, ∫ a, ψ (w, a) * F (w, a) ∂ρ ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hψ.measurable.ennreal_ofReal
    (.of_forall fun z => ENNReal.ofReal_lt_top)]
  have he (z : W × A) : (ENNReal.ofReal (ψ z)).toReal • F z = ψ z * F z := by
    rw [ENNReal.toReal_ofReal (h₀ z), smul_eq_mul]
  simp only [he]
  refine integral_prod _ (Integrable.of_bound (hψ.measurable.mul hF).aestronglyMeasurable (C * M)
    (.of_forall fun z => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hψ.bound z) (hM z) (abs_nonneg _) ((abs_nonneg _).trans (hψ.bound z))

private theorem mean_sq {μ : Measure W} [IsProbabilityMeasure μ] {f : W → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ w, |f w| ≤ M) : (∫ w, f w ∂μ) ^ 2 ≤ ∫ w, f w ^ 2 ∂μ := by
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable M (.of_forall hM)
  have hs : Integrable (fun w => f w ^ 2) μ :=
    Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (M ^ 2) (.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM w) 2)
  let c := ∫ w, f w ∂μ
  have h₀ : 0 ≤ ∫ w, (f w - c) ^ 2 ∂μ := integral_nonneg fun w => sq_nonneg _
  have he : ∫ w, (f w - c) ^ 2 ∂μ = (∫ w, f w ^ 2 ∂μ) - 2 * c * c + c ^ 2 := by
    have hx (w : W) : (f w - c) ^ 2 = f w ^ 2 - 2 * c * f w + c ^ 2 := by ring
    simp only [hx]
    have h₁ := integral_add (hs.sub (hi.const_mul (2 * c))) (integrable_const (μ := μ) (c ^ 2))
    have h₂ := integral_sub hs (hi.const_mul (2 * c))
    rw [integral_const, probReal_univ, one_smul] at h₁
    rw [integral_const_mul] at h₂
    exact h₁.trans (congrArg (· + c ^ 2) h₂)
  rw [he] at h₀
  change c ^ 2 ≤ _
  nlinarith

/-- The pairing of a difference with a function of the first variable. -/
private theorem pairing_le {J : Measure (W × A)} {μ : Measure W} {ρ : Measure A}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] {ψ : W × A → ℝ} {C : ℝ}
    (hψ : IsKernel ψ C) (h₀ : ∀ z, 0 ≤ ψ z)
    (hJ : J = (μ.prod ρ).withDensity fun z => ENNReal.ofReal (ψ z))
    {g : A → ℝ} (hg : Measurable g) (hg' : ∀ a, |g a| ≤ 2) {Y : W → ℝ} (hY : Measurable Y)
    {M : ℝ} (hM : ∀ w, |Y w| ≤ M) {κ : ℝ}
    (hκ : ∫ w, (∫ a, ψ (w, a) * g a ∂ρ) ^ 2 ∂μ ≤ κ) :
    (∫ z, g z.2 * Y z.1 ∂J) ^ 2 ≤ 2 * √κ * ∫ z, Y z.1 ^ 2 ∂J := by
  have hC : 0 ≤ C := by
    obtain ⟨w⟩ := nonempty_of_isProbabilityMeasure μ
    obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure ρ
    exact (h₀ (w, a)).trans ((le_abs_self _).trans (hψ.bound (w, a)))
  let T (w : W) : ℝ := ∫ a, ψ (w, a) * g a ∂ρ
  let m (w : W) : ℝ := ∫ a, ψ (w, a) ∂ρ
  have hrow (w : W) : Integrable (fun a => ψ (w, a)) ρ :=
    Integrable.of_bound (hψ.measurable.comp measurable_prodMk_left).aestronglyMeasurable C
      (.of_forall fun a => hψ.bound (w, a))
  have hTm : Measurable T := (hψ.measurable.mul (hg.comp measurable_snd)).stronglyMeasurable
    |>.integral_prod_right' |>.measurable
  have hmm : Measurable m := hψ.measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hTa : Measurable fun w => |T w| := hTm.norm
  have hYa : Measurable fun w => |Y w| := hY.norm
  have hm₀ (w : W) : 0 ≤ m w := integral_nonneg fun a => h₀ (w, a)
  have hmC (w : W) : m w ≤ C := by
    refine (integral_mono (hrow w) (integrable_const C)
      fun a => (le_abs_self _).trans (hψ.bound (w, a))).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  have hTle (w : W) : |T w| ≤ 2 * m w := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun a => abs_nonneg _)
      ((hrow w).const_mul 2) (.of_forall fun a => ?_)
    dsimp only
    rw [abs_mul, abs_of_nonneg (h₀ (w, a)), mul_comm]
    exact mul_le_mul_of_nonneg_right (hg' a) (h₀ (w, a))
  have hM₀ : 0 ≤ M := by
    obtain ⟨w⟩ := nonempty_of_isProbabilityMeasure μ
    exact (abs_nonneg _).trans (hM w)
  have h₁ : ∫ z, g z.2 * Y z.1 ∂J = ∫ w, T w * Y w ∂μ := by
    rw [hJ, integral_density (F := fun z => g z.2 * Y z.1) hψ h₀
      ((hg.comp measurable_snd).mul (hY.comp measurable_fst)) (M := 2 * M) fun z => by
        rw [abs_mul]
        exact mul_le_mul (hg' _) (hM _) (abs_nonneg _) zero_le_two]
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [T, ← integral_mul_const, mul_assoc]
  have h₂ : ∫ z, Y z.1 ^ 2 ∂J = ∫ w, m w * Y w ^ 2 ∂μ := by
    rw [hJ, integral_density (F := fun z => Y z.1 ^ 2) hψ h₀ ((hY.comp measurable_fst).pow_const 2)
      (M := M ^ 2) fun z => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2]
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [m, ← integral_mul_const]
  let u (w : W) : ℝ := √|T w|
  let v (w : W) : ℝ := √(m w) * |Y w|
  have hu : MemLp u (ENNReal.ofReal 2) μ := by
    refine MemLp.of_bound hTa.sqrt.aestronglyMeasurable √(2 * C) (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((hTle w).trans (mul_le_mul_of_nonneg_left (hmC w) zero_le_two))
  have hv : MemLp v (ENNReal.ofReal 2) μ := by
    refine MemLp.of_bound (hmm.sqrt.mul hYa).aestronglyMeasurable (√C * M)
      (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))]
    exact mul_le_mul (Real.sqrt_le_sqrt (hmC w)) (hM w) (abs_nonneg _) (Real.sqrt_nonneg _)
  have h₃ : |∫ w, T w * Y w ∂μ| ≤ √2 * ∫ w, u w * v w ∂μ := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    have hi : Integrable (fun w => √2 * (u w * v w)) μ := by
      refine (MemLp.integrable_mul (p := 2) (q := 2) ?_ ?_).const_mul _
      · simpa using hu
      · simpa using hv
    refine integral_mono_of_nonneg (.of_forall fun w => abs_nonneg _) hi (.of_forall fun w => ?_)
    dsimp only
    have hk : |T w| ≤ √2 * (√|T w| * √(m w)) := by
      have := Real.sqrt_le_sqrt (hTle w)
      rw [Real.sqrt_mul zero_le_two] at this
      calc
        |T w| = √|T w| * √|T w| := (Real.mul_self_sqrt (abs_nonneg _)).symm
        _ ≤ √|T w| * (√2 * √(m w)) := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
        _ = _ := by ring
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right hk (abs_nonneg _)).trans_eq ?_
    simp only [u, v]
    ring
  have h₄ := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (Real.HolderConjugate.two_two)
    (.of_forall fun w => Real.sqrt_nonneg |T w|)
    (.of_forall fun w => mul_nonneg (Real.sqrt_nonneg (m w)) (abs_nonneg (Y w))) hu hv
  have h₅ : ∫ w, u w ^ (2 : ℝ) ∂μ = ∫ w, |T w| ∂μ := by
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [u, Real.rpow_two, Real.sq_sqrt (abs_nonneg _)]
  have h₆ : ∫ w, v w ^ (2 : ℝ) ∂μ = ∫ w, m w * Y w ^ 2 ∂μ := by
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [v, Real.rpow_two, mul_pow, Real.sq_sqrt (hm₀ w), sq_abs]
  have h₇ : ∫ w, |T w| ∂μ ≤ √κ := by
    refine Real.le_sqrt_of_sq_le ((mean_sq hTa (M := 2 * C) fun w => ?_).trans ?_)
    · rw [abs_abs]
      exact (hTle w).trans (mul_le_mul_of_nonneg_left (hmC w) zero_le_two)
    · simpa only [sq_abs] using hκ
  rw [h₅, h₆, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h₄
  have h₈ : 0 ≤ ∫ w, |T w| ∂μ := integral_nonneg fun w => abs_nonneg _
  have h₉ : 0 ≤ ∫ w, m w * Y w ^ 2 ∂μ :=
    integral_nonneg fun w => mul_nonneg (hm₀ w) (sq_nonneg _)
  have h₁₀ : 0 ≤ ∫ w, u w * v w ∂μ := integral_nonneg fun w =>
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
  rw [h₁, h₂, ← sq_abs]
  calc
    _ ≤ (√2 * ∫ w, u w * v w ∂μ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
    _ = 2 * (∫ w, u w * v w ∂μ) ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
    _ ≤ 2 * (√(∫ w, |T w| ∂μ) * √(∫ w, m w * Y w ^ 2 ∂μ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁₀ h₄ 2) zero_le_two
    _ = 2 * (∫ w, |T w| ∂μ) * ∫ w, m w * Y w ^ 2 ∂μ := by
      rw [mul_pow, Real.sq_sqrt h₈, Real.sq_sqrt h₉]
      ring
    _ ≤ _ := by gcongr

/-- A finite net for the second variable, tested by functions of the first. -/
theorem joint_net {C : ℝ} (hC : 0 ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ {W A : Type} [MeasurableSpace W] [MeasurableSpace A] (J : Measure (W × A))
      (μ : Measure W) (ρ : Measure A) [IsProbabilityMeasure J] [IsProbabilityMeasure μ]
      [IsProbabilityMeasure ρ], J ≤ ENNReal.ofReal C • μ.prod ρ →
        ∃ X : Fin N → A → ℝ, (∀ j, IsUnit (X j)) ∧ ∀ f : A → ℝ, IsUnit f → ∃ j,
          ∀ Y : W → ℝ, Measurable Y → (∃ M : ℝ, ∀ w, |Y w| ≤ M) →
            (∫ z, (f z.2 - X j z.2) * Y z.1 ∂J) ^ 2 ≤ δ * ∫ z, Y z.1 ^ 2 ∂J := by
  obtain ⟨N, hN⟩ := kernel_net C (κ := (δ / 2) ^ 2) (by positivity)
  refine ⟨N, fun J μ ρ _ _ _ hJ => ?_⟩
  obtain ⟨ψ, hψ, h₀, he⟩ := exists_density hC hJ
  obtain ⟨X, hX, hx⟩ := hN μ ρ ψ hψ
  refine ⟨X, hX, fun f hf => ?_⟩
  obtain ⟨j, hj⟩ := hx f hf
  refine ⟨j, fun Y hY ⟨M, hM⟩ => ?_⟩
  have h := pairing_le hψ h₀ he (hf.measurable.sub (hX j).measurable) (fun a => by
    have h₁ := hf.bound a
    have h₂ := (hX j).bound a
    exact (abs_sub _ _).trans (by linarith)) hY hM hj
  rw [Real.sqrt_sq (by positivity)] at h
  refine h.trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net
end
