module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Tail.Covariance
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Compare the conditional means obtained from a local report and
the complete terminal observation. The square of their difference
is a single conditional covariance, with no lower bound on the
probabilities of the observed words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Tail

open Filter MeasureTheory ProbabilityTheory Stress.Fixed.Gap.Report

variable {Ω U V Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace U]
    [mV : MeasurableSpace V] [mY : MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ}

private theorem replace_mean {F G H : Ω → ℝ} {β : Type} [m : MeasurableSpace β] {p : Ω → β}
    (hm : Measurable p) (hf : Test F B) (hg : Test G B) (he : μ[F | m.comap p] =ᵐ[μ] H)
    (h : Measurable[m.comap p] G) :
    (∫ a, F a * G a ∂μ) = ∫ a, H a * G a ∂μ := by
  have hi := (hf.mul hg).integrable μ
  have hv := condExp_mul_of_stronglyMeasurable_right h.stronglyMeasurable
    (show Integrable (F * G) μ from hi) (hf.integrable μ)
  exact (integral_condExp (μ := μ) (f := F * G) hm.comap_le).symm.trans
    (integral_congr_ae (hv.trans (he.mul (EventuallyEq.rfl))))

private theorem identity {F A D : Ω → ℝ} (ha : Test A B) (hd : Test D B)
    (h₁ : (∫ x, F x * A x ∂μ) = ∫ x, A x * A x ∂μ)
    (h₂ : (∫ x, F x * D x ∂μ) = ∫ x, A x * D x ∂μ)
    (h₃ : (∫ x, F x * D x ∂μ) = ∫ x, D x * D x ∂μ) :
    (∫ x, |A x - D x|^2 ∂μ) =
      (∫ x, F x * A x ∂μ) - ∫ x, D x * A x ∂μ := by
  have ha' := (ha.mul ha).integrable μ
  have hd' := (hd.mul hd).integrable μ
  have hda := (hd.mul ha).integrable μ
  have had := (ha.mul hd).integrable μ
  have he (x) : |A x - D x|^2 =
      (A x * A x - D x * A x) - (A x * D x - D x * D x) := by
    rw [sq_abs]
    ring
  simp_rw [he]
  have hi : Integrable (fun x => A x * A x - D x * A x) μ := ha'.sub hda
  have hj : Integrable (fun x => A x * D x - D x * D x) μ := had.sub hd'
  rw [integral_sub hi hj,integral_sub ha' hda,
    integral_sub had hd',← h₂,← h₃,sub_self,sub_zero,h₁]

variable [StandardBorelSpace U] [StandardBorelSpace V] [Nonempty U] [Nonempty V]
    {x : Ω → U} {z : Ω → V} {R : Ω → Y} {f : U → ℝ}

theorem projection (hx : Measurable x) (hz : Measurable z) (hr : Measurable R)
    (hl : mY.comap R ≤ mV.comap z) (hf : Test f B) :
    (∫ a, |(μ[f ∘ x | mV.comap z]) a - (μ[f ∘ x | mY.comap R]) a|^2 ∂μ) ≤
      2 * B^2 * error μ x z R := by
  let A := predict μ x z f
  let D := predict μ x R f
  have ha : Test A B := predict_test μ x z hf
  have hd : Test D B := predict_test μ x R hf
  have hF := hf.comp hx
  have hA := ha.comp hz
  have hD := hd.comp hr
  have h₁ : μ[f ∘ x | mV.comap z] =ᵐ[μ] A ∘ z :=
    condExp_ae_eq_integral_condDistrib hz hx.aemeasurable hf.1.stronglyMeasurable (hF.integrable μ)
  have h₂ : μ[f ∘ x | mY.comap R] =ᵐ[μ] D ∘ R :=
    condExp_ae_eq_integral_condDistrib hr hx.aemeasurable hf.1.stronglyMeasurable (hF.integrable μ)
  have ma : Measurable[mV.comap z] (A ∘ z) := ha.1.comp (comap_measurable _)
  have md : Measurable[mY.comap R] (D ∘ R) := hd.1.comp (comap_measurable _)
  have he := identity hA hD (replace_mean hz hF hA h₁ ma)
    (replace_mean hz hF hD h₁ (md.mono hl le_rfl))
    (replace_mean hr hF hD h₂ md)
  refine le_trans (le_of_eq (Eq.trans (integral_congr_ae ?_) he))
    ((le_abs_self _).trans (covariance hx hz hr hf ha))
  filter_upwards [h₁,h₂] with a h₁' h₂'
  rw [h₁',h₂']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Tail
end
