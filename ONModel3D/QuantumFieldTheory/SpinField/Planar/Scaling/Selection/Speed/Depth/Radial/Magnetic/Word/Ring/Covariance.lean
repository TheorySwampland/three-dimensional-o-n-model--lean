module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Bounded

/-! Use disintegration against the same last ring for arbitrary
bounded exterior tests. The variation cost is linear in their bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring

open MeasureTheory ProbabilityTheory Filter
open Stress.Fixed.Gap.Report (Test error)
open Recovery.Tail (predict covariance)
open scoped Classical ProbabilityTheory

variable {Ω U V Y : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    [mV : MeasurableSpace V] [mY : MeasurableSpace Y]
    [StandardBorelSpace U] [StandardBorelSpace V] [Nonempty U] [Nonempty V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B δ : ℝ}
    {x : Ω → U} {z : Ω → V} {R : Ω → Y} {f : U → ℝ} {W : Ω → ℝ}

theorem condition (hx : Measurable x) (hz : Measurable z) (hr : Measurable R)
    (he : Stress.Fixed.Gap.Report.error μ x z R ≤ δ)
    (hf : Test f 1) (hB : 0 ≤ B) (hw : Measurable[mV.comap z] W)
    (hb : ∀ᵐ a ∂μ, |W a| ≤ B) :
    |(∫ a, μ[f ∘ x | mY.comap R] a * W a ∂μ) -
      ∫ a, f (x a) * W a ∂μ| ≤ (2*δ)*B := by
  obtain ⟨g,hg,hW⟩ := remote_test hB hw hb
  have h₁ : μ[f ∘ x | mY.comap R] =ᵐ[μ] predict μ x R f ∘ R :=
    condExp_ae_eq_integral_condDistrib hr hx.aemeasurable hf.1.stronglyMeasurable
      ((hf.comp hx).integrable μ)
  have h₂ : (∫ a, μ[f ∘ x | mY.comap R] a * W a ∂μ) =
      (∫ a, predict μ x R f (R a) * g (z a) ∂μ) * B := by
    rw [← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [h₁,hW] with a ha hb'
    rw [ha,hb',Function.comp_apply,mul_assoc]
  have h₃ : (∫ a, f (x a) * W a ∂μ) = (∫ a, f (x a) * g (z a) ∂μ) * B := by
    rw [← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [hW] with a ha
    rw [ha,mul_assoc]
  rw [h₂,h₃,← sub_mul,abs_mul,abs_of_nonneg hB,abs_sub_comm]
  have ht := Recovery.Tail.covariance (μ := μ) hx hz hr hf hg
  rw [one_pow,mul_one] at ht
  exact mul_le_mul_of_nonneg_right
    (ht.trans (mul_le_mul_of_nonneg_left he zero_le_two)) hB

theorem power_condition (hx : Measurable x) (hz : Measurable z) (hr : Measurable R)
    (he : Stress.Fixed.Gap.Report.error μ x z R ≤ δ)
    {F : Ω → ℝ} (hF : Measurable[(inferInstance : MeasurableSpace U).comap x] F)
    (hf : ∀ᵐ a ∂μ, |F a| ≤ 1) (d : ℕ) (hB : 0 ≤ B)
    (hw : Measurable[mV.comap z] W) (hb : ∀ᵐ a ∂μ, |W a| ≤ B) :
    |(∫ a, μ[F^d | mY.comap R] a * W a ∂μ) -
      ∫ a, F a ^ d * W a ∂μ| ≤ (2*δ)*B := by
  obtain ⟨g,hg,h⟩ := remote_test (μ := μ) zero_le_one (hF.pow_const d)
    (hf.mono fun a ha => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ha)
  simp only [mul_one] at h
  have h₁ : F ^ d =ᵐ[μ] g ∘ x := h
  have h₂ := condition hx hz hr he hg hB hw hb
  have h₃ := condExp_congr_ae (m := mY.comap R) h₁
  have h₄ : (∫ a, μ[F^d | mY.comap R] a * W a ∂μ) =
      ∫ a, μ[g ∘ x | mY.comap R] a * W a ∂μ :=
    integral_congr_ae (h₃.mul EventuallyEq.rfl)
  have h₅ : (∫ a, F a ^ d * W a ∂μ) = ∫ a, g (x a) * W a ∂μ :=
    integral_congr_ae (h₁.mul EventuallyEq.rfl)
  rw [h₄,h₅]
  exact h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring
end
