module

public import ONModel3D.StatisticalMechanics.Directional.Tilt
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith

/-! Pass from two almost-everywhere oscillation bounds to the normalized
density estimate of ising-ii/random.md, lines 93–105. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open MeasureTheory Filter

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem density_range {r : X → ℝ} {K : ℝ} (hK : 0 < K)
    (hp : ∀ᵐ x ∂μ, 0 < r x) (hi : Integrable r μ)
    (ht : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, r x ≤ K * r y) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ x ∂μ, r x ∈ Set.Icc a (a*K) := by
  have hb : IsCoboundedUnder (· ≥ ·) (ae μ) r := by
    refine ⟨∫ x, r x ∂μ, fun s hs => ?_⟩
    have hs' : (fun _ => s) ≤ᵐ[μ] r := hs
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae (integrable_const s) hi hs'
  have hu : ∀ᵐ x ∂μ, r x / K ≤ essInf r μ := by
    filter_upwards [ht] with x hx
    exact le_essInf_of_ae_le _ (hx.mono fun _ hy => (div_le_iff₀' hK).mpr hy) hb
  obtain ⟨x,hx,hx'⟩ := (hp.and hu).exists
  refine ⟨essInf r μ, (div_pos hx hK).trans_le hx', ?_⟩
  have hl : IsBoundedUnder (· ≥ ·) (ae μ) r := ⟨0, hp.mono fun _ h => h.le⟩
  filter_upwards [ae_essInf_le hl, hu] with y hy hy'
  exact ⟨hy, (div_le_iff₀ hK).mp hy'⟩

private theorem test_range {f : X → ℝ} {d : ℝ}
    (hs : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, |f x - f y| ≤ d) :
    ∃ l : ℝ, ∀ᵐ x ∂μ, f x - l ∈ Set.Icc (0:ℝ) d := by
  obtain ⟨x,hx⟩ := hs.exists
  have hl : IsBoundedUnder (· ≥ ·) (ae μ) f :=
    ⟨f x - d, hx.mono fun _ h => by dsimp; linarith only [(abs_le.mp h).2]⟩
  have hu : IsBoundedUnder (· ≤ ·) (ae μ) f :=
    ⟨f x + d, hx.mono fun _ h => by dsimp; linarith only [(abs_le.mp h).1]⟩
  refine ⟨essInf f μ, ?_⟩
  filter_upwards [ae_essInf_le hl, hs] with y hy hy'
  have h : f y - d ≤ essInf f μ :=
    le_essInf_of_ae_le _ (hy'.mono fun _ h => by dsimp; linarith only [(abs_le.mp h).2])
      hu.isCoboundedUnder_ge
  exact ⟨sub_nonneg.mpr hy, by linarith only [h]⟩

theorem spread_le (μ : Measure X) [IsProbabilityMeasure μ] {r f : X → ℝ}
    (hr : Measurable r) (hf : Measurable f) (hp : ∀ᵐ x ∂μ, 0 < r x)
    (hn : (∫ x, r x ∂μ) = 1) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hs : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, |f x - f y| ≤ d)
    (ht : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, r x ≤ Real.exp (4*c) * r y) :
    |(∫ x, r x * f x ∂μ) - ∫ x, f x ∂μ| ≤ Real.tanh c * d := by
  have hi : Integrable r μ := Integrable.of_integral_ne_zero (by rw [hn]; exact one_ne_zero)
  obtain ⟨a, ha, hR⟩ := density_range (Real.exp_pos _) hp hi ht
  obtain ⟨l, hL⟩ := test_range hs
  let g (x : X) := (f x - l) / d
  have hg : Measurable g := (hf.sub measurable_const).div_const _
  have hG : ∀ᵐ x ∂μ, g x ∈ Set.Icc (0:ℝ) 1 ∧ f x = g x * d + l := by
    filter_upwards [hL] with x hx
    unfold g
    rcases hd.eq_or_lt with rfl | hd'
    · simp only [div_zero, mul_zero, zero_add, Set.mem_Icc, le_refl, zero_le_one, and_self, true_and]
      exact sub_eq_zero.mp (le_antisymm hx.2 hx.1)
    · exact ⟨⟨div_nonneg hx.1 hd, (div_le_one hd').mpr hx.2⟩,
        by rw [div_mul_cancel₀ _ hd'.ne', sub_add_cancel]⟩
  have hj : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1 := hG.mono fun _ hx => by
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1.1]
    exact hx.1.2
  have hg' := Integrable.of_bound hg.aestronglyMeasurable 1 hj
  have hr' := hi.mul_bdd hg.aestronglyMeasurable hj
  have h₁ : (∫ x, f x ∂μ) = (∫ x, g x ∂μ) * d + l := by
    rw [integral_congr_ae (show f =ᵐ[μ] fun x => g x * d + l from hG.mono fun _ h => h.2),
      integral_add (hg'.mul_const d) (integrable_const _), integral_mul_const,
      integral_const, probReal_univ, one_smul]
  have h₂ : (∫ x, r x * f x ∂μ) = (∫ x, r x * g x ∂μ) * d + l := by
    have he : (fun x => r x * f x) =ᵐ[μ] fun x => r x * g x * d + r x * l := by
      filter_upwards [hG] with x hx
      rw [hx.2, mul_add, mul_assoc]
    rw [integral_congr_ae he, integral_add (hr'.mul_const d) (hi.mul_const l),
      integral_mul_const, integral_mul_const, hn, one_mul]
  rw [h₂, h₁, add_sub_add_right_eq_sub, ← sub_mul, abs_mul, abs_of_nonneg hd]
  exact mul_le_mul_of_nonneg_right
    (tilt_le μ hr hg hR (hG.mono fun _ h => h.1) hn ha hc le_rfl) hd

end QFTModel.ONModel3D.StatisticalMechanics.Directional
