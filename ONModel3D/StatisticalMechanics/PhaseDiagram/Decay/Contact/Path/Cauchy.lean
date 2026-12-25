module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Affinity

/-! The Cauchy step of summable/contact.md. A centered reading `S` whose mean
under the density `R` is at least `m` costs `m ^ 2` in the squared Hellinger distance
times its two second moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path

open MeasureTheory

theorem cauchy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {S R : Ω → ℝ} (hS : Measurable S) (hR : Measurable R) {K M m d e₀ e₁ : ℝ}
    (hK : ∀ᵐ x ∂μ, |S x| ≤ K) (hM : ∀ᵐ x ∂μ, 0 ≤ R x ∧ R x ≤ M) (hc : ∫ x, S x ∂μ = 0)
    (hm : m ≤ ∫ x, S x * R x ∂μ) (hd : ∫ x, (√(R x) - 1) ^ 2 ∂μ ≤ d)
    (h₀ : ∫ x, S x ^ 2 ∂μ ≤ e₀) (h₁ : ∫ x, S x ^ 2 * R x ∂μ ≤ e₁) :
    max 0 m ^ 2 ≤ 2 * d * (e₀ + e₁) := by
  have hb {F : Ω → ℝ} (hF : Measurable F) {L : ℝ} (hL : ∀ᵐ x ∂μ, |F x| ≤ L) : Integrable F μ :=
    Integrable.of_bound hF.aestronglyMeasurable L hL
  have iS : Integrable S μ := hb hS hK
  have iSR : Integrable (fun x => S x * R x) μ := hb (hS.mul hR) (L := K * M) (by
    filter_upwards [hK, hM] with x h h'
    rw [abs_mul, abs_of_nonneg h'.1]
    exact mul_le_mul h h'.2 h'.1 ((abs_nonneg _).trans h))
  have iS2 : Integrable (fun x => S x ^ 2) μ := hb (hS.pow_const 2) (L := K ^ 2) (by
    filter_upwards [hK] with x h
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2)
  have iS2R : Integrable (fun x => S x ^ 2 * R x) μ := hb ((hS.pow_const 2).mul hR)
    (L := K ^ 2 * M) (by
    filter_upwards [hK, hM] with x h h'
    rw [abs_mul, abs_pow, abs_of_nonneg h'.1]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h 2) h'.2 h'.1 (sq_nonneg _))
  let u : Ω → ℝ := fun x => √(R x) - 1
  let v : Ω → ℝ := fun x => S x * (√(R x) + 1)
  have hu : Measurable u := hR.sqrt.sub_const 1
  have hv : Measurable v := hS.mul (hR.sqrt.add_const 1)
  have hr : ∀ᵐ x ∂μ, √(R x) ≤ √M := hM.mono fun x h => Real.sqrt_le_sqrt h.2
  have hu' : ∀ᵐ x ∂μ, |u x| ≤ √M + 1 := hr.mono fun x h =>
    (abs_sub _ _).trans (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_one]; linarith)
  have hv' : ∀ᵐ x ∂μ, |v x| ≤ K * (√M + 1) := by
    filter_upwards [hK, hr] with x h h'
    rw [abs_mul, abs_of_nonneg (show 0 ≤ √(R x) + 1 by positivity)]
    exact mul_le_mul h (by linarith) (by positivity) ((abs_nonneg _).trans h)
  have l2 {F : Ω → ℝ} (hF : Measurable F) {L : ℝ} (hL : ∀ᵐ x ∂μ, |F x| ≤ L) : MemLp F 2 μ :=
    MemLp.of_bound hF.aestronglyMeasurable L hL
  have hprod : ∫ x, u x * v x ∂μ = ∫ x, S x * R x ∂μ := by
    have he : ∫ x, u x * v x ∂μ = ∫ x, (S x * R x - S x) ∂μ := integral_congr_ae (by
      filter_upwards [hM] with x h
      have := Real.mul_self_sqrt h.1
      simp only [u, v]
      linear_combination S x * this)
    rw [he, integral_sub iSR iS, hc, sub_zero]
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun x => |u x|) (g := fun x => |v x|) (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) (by simpa [Pi.abs_def] using (l2 hu hu').abs)
    (by simpa [Pi.abs_def] using (l2 hv hv').abs)
  simp only [Real.rpow_two, sq_abs] at hcs
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hcs
  have hv2 : ∫ x, v x ^ 2 ∂μ ≤ 2 * (e₀ + e₁) := by
    have : ∫ x, v x ^ 2 ∂μ ≤ ∫ x, 2 * (S x ^ 2 + S x ^ 2 * R x) ∂μ := by
      refine integral_mono_ae ((l2 hv hv').integrable_sq) ((iS2.add iS2R).const_mul 2) ?_
      filter_upwards [hM] with x h
      have := Real.mul_self_sqrt h.1
      simp only [v]
      nlinarith [mul_nonneg (sq_nonneg (S x)) (sq_nonneg (√(R x) - 1))]
    refine this.trans ?_
    rw [integral_const_mul, integral_add iS2 iS2R]
    linarith
  have hle : max 0 m ≤ √d * √(2 * (e₀ + e₁)) := by
    refine max_le (by positivity) (hm.trans (hprod.symm.le.trans ?_))
    refine (integral_mono (hb (hu.mul hv) (L := (√M + 1) * (K * (√M + 1))) ?_)
      (hb (hu.abs.mul hv.abs) (L := (√M + 1) * (K * (√M + 1))) ?_)
      fun x => (le_abs_self _).trans (abs_mul _ _).le).trans
      (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hd) (Real.sqrt_le_sqrt hv2)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    · filter_upwards [hu', hv'] with x h h'
      change |u x * v x| ≤ _
      rw [abs_mul]
      exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)
    · filter_upwards [hu', hv'] with x h h'
      change abs (|u x| * |v x|) ≤ _
      rw [abs_mul, abs_abs, abs_abs]
      exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)
  have hd0 : 0 ≤ d := (integral_nonneg fun _ => sq_nonneg _).trans hd
  have he0 : 0 ≤ 2 * (e₀ + e₁) := (integral_nonneg fun _ => sq_nonneg _).trans hv2
  calc max 0 m ^ 2 ≤ (√d * √(2 * (e₀ + e₁))) ^ 2 := pow_le_pow_left₀ (le_max_left _ _) hle 2
    _ = 2 * d * (e₀ + e₁) := by rw [mul_pow, Real.sq_sqrt hd0, Real.sq_sqrt he0]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
end
