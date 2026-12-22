module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Trial.Screen
public import Mathlib.MeasureTheory.Integral.Prod

/-! Average a single fresh wave at fixed paths, then average the retained
mass over the old records as in `returnmark/step.md`. Only records with
positive continuation mass require a trial estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Trial

open MeasureTheory Set
open scoped ENNReal

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {Z : Ω → ℝ} {S : Set (Ω × Ξ)} {c C l : ℝ}

theorem wave_mass (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure ν] :
    (μ.prod ν).real univ = μ.real univ := by
  rw [← univ_prod_univ, measureReal_prod_prod, probReal_univ (μ := ν), mul_one]

/-- The endpoint is part of the bridge variable. The event is tested against
the independent wave at fixed bridge, with no restriction on its dependence
on either variable. -/
theorem screened_mark (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (hZ : Integrable Z μ) (hS : MeasurableSet S) :
    (∫ z in S, Z z.1 ∂μ.prod ν) = ∫ x, Z x * ν.real {w | (x, w) ∈ S} ∂μ := by
  rw [← integral_indicator hS, integral_prod _ ((hZ.comp_fst ν).indicator hS)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hm : MeasurableSet {w | (x, w) ∈ S} :=
    hS.preimage (measurable_const.prodMk measurable_id)
  have he : (fun w => S.indicator (fun z => Z z.1) (x, w)) =
      {w | (x, w) ∈ S}.indicator (fun _ => Z x) := by
    ext w
    by_cases hw : (x, w) ∈ S <;> simp [hw]
  dsimp only
  rw [he, integral_indicator_const (Z x) hm, smul_eq_mul, mul_comm]

theorem Estimate.with_wave (hS : MeasurableSet S)
    (hi : Integrable Z μ) (hj : Integrable (fun x => Z x ^ 2) μ)
    (h₁ : c * μ.real univ ≤ ∫ x, Z x ∂μ)
    (h₂ : (∫ x, Z x ^ 2 ∂μ) ≤ C * μ.real univ)
    (h₃ : (∫ x, Z x * ν.real {w | (x, w) ∈ S} ∂μ) ≤ c / 2 * μ.real univ) :
    Estimate (μ.prod ν) (fun z => Z z.1) S c C := by
  refine ⟨hS, hi.comp_fst ν, hj.comp_fst ν, ?_, ?_, ?_⟩
  · rwa [wave_mass, integral_fun_fst Z, probReal_univ (μ := ν), one_smul]
  · rwa [wave_mass, integral_fun_fst (fun x => Z x ^ 2), probReal_univ (μ := ν), one_smul]
  · rwa [wave_mass, screened_mark ν hi hS]

/-- The dyadic estimate also holds when the trial measure vanishes. -/
theorem retained_mass (hc : 0 < c) (hC : 0 < C) (hl : l ≤ 1 / 2)
    {E : Set Ω} (h : 0 < μ.real univ → Estimate μ Z E c C) :
    (∫ x, keep l E x ∂μ) ≤ (2 : ℝ) ^ (-cost c C) * μ.real univ := by
  by_cases h0 : μ = 0
  · simp [h0]
  let : NeZero μ := ⟨h0⟩
  have hm : 0 < μ.real univ := measureReal_univ_pos
  rw [(cost_spec hc hC ((h hm).loss_le_one hc hC hm)).2]
  exact (h hm).retained hc hC hl

/-- Integrating over the old, unnormalized prefix measure preserves the same
factor. Both `W` and the reserve can vary with the arrival record. -/
theorem average_retained {A : Type*} [MeasurableSpace A] {ρ : Measure A}
    (W : A → ℝ≥0∞) (M : A → Measure Ω) [∀ a, IsFiniteMeasure (M a)]
    (F : A → Ω → ℝ) (E : A → Set Ω) (reserve : A → ℝ)
    (hc : 0 < c) (hC : 0 < C)
    (hl : ∀ᵐ a ∂ρ, reserve a ∈ Icc (0 : ℝ) (1 / 2))
    (h : ∀ᵐ a ∂ρ, 0 < (M a).real univ → Estimate (M a) (F a) (E a) c C) :
    (∫⁻ a, W a * ∫⁻ x, ENNReal.ofReal (keep (reserve a) (E a) x) ∂M a ∂ρ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-cost c C)) * ∫⁻ a, W a * M a univ ∂ρ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hl, h] with a ha he
  rw [mul_left_comm]
  apply mul_le_mul_right
  by_cases h0 : M a = 0
  · simp [h0]
  let : NeZero (M a) := ⟨h0⟩
  have hm := (he measureReal_univ_pos).measurable
  have hn : 0 ≤ᵐ[M a] keep (reserve a) (E a) :=
    ae_of_all _ fun x => ha.1.trans
      (keep_bounds (ha.2.trans (by norm_num)) (E a) x).1
  have hb := ENNReal.ofReal_le_ofReal (retained_mass hc hC ha.2 he)
  rwa [ofReal_integral_eq_lintegral_ofReal (integrable_keep _ hm) hn,
    ENNReal.ofReal_mul (by positivity), ofReal_measureReal] at hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Trial
end
