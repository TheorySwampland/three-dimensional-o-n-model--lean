module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.Density

/-! A letter of zero mass costs nothing. For every other letter its
probability cancels the denominator of the conditional density. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation

open MeasureTheory Filter
open Compact (Approx Joint)

variable {Ω : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {K : Ω × Ω → ℝ}

theorem letter {D : Set Ω} {f : Ω → ℝ} (hf : Integrable f μ) (g a : ℝ) :
    μ.real D * |g - a / μ.real D| ≤
        (∫ y in D, |f y - g| ∂μ) + |(∫ y in D, f y ∂μ) - a| := by
  by_cases hz : μ.real D = 0
  · rw [hz,zero_mul]
    exact add_nonneg (integral_nonneg fun _ => abs_nonneg _) (abs_nonneg _)
  conv_lhs =>
    lhs
    rw [← abs_of_nonneg (measureReal_nonneg (μ := μ) (s := D))]
  rw [← abs_mul,mul_sub,mul_div_cancel₀ _ hz]
  refine (abs_sub_le _ (∫ y in D, f y ∂μ) _).trans (add_le_add ?_ le_rfl)
  rw [abs_sub_comm,← smul_eq_mul,← setIntegral_const,
    ← integral_sub hf.integrableOn (integrable_const _)]
  simpa only [Real.norm_eq_abs] using
    norm_integral_le_integral_norm (μ := μ.restrict D) (fun y => f y - g)

variable {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] {f : Ω → J}

theorem letter_sum (hf : Measurable f) {H : Ω → ℝ} (g a : J → ℝ)
    (hh : Integrable H μ) (hd : Integrable (fun y => |H y - g (f y)|) μ) :
    (∫ y, |g (f y) - a (f y) / μ.real (cell f (f y))| ∂μ) ≤
      (∫ y, |H y - g (f y)| ∂μ) + ∑ j, |(∫ y in cell f j, H y ∂μ) - a j| := by
  let c (j : J) := |g j - a j / μ.real (cell f j)|
  change (∫ y, c (f y) ∂μ) ≤ _
  rw [integral_values hf c,cells hf hd,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have he : Set.EqOn (fun y => |H y - g (f y)|) (fun y => |H y - g j|) (cell f j) := by
    intro y hy
    exact congrArg (fun k => |H y - g k|) hy
  rw [setIntegral_congr_fun (measurable_cell hf j) he]
  exact letter hh _ _

theorem integrable_code (hf : Measurable f) {g : J → Ω → ℝ}
    (hg : ∀ j, Integrable (g j) μ) :
    Integrable (fun q => g (f q.2) q.1) (μ.prod μ) :=
  integrable_select (hf.comp measurable_snd) (G := fun j q => g j q.1)
    (fun j => (hg j).comp_fst μ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation
