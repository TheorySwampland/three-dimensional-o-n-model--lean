module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Padding

/-! Transfer conditional covariances at the first two powers back
to the original law. Only the observed annulus is retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ProbabilityTheory

variable {Ω D : Type} {Y O : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [mD : MeasurableSpace D]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : Measure D} [IsProbabilityMeasure p]
    {JH : MeasurableSpace (Ω × D) × MeasurableSpace (Ω × D)}
    {F W : Ω → ℝ} {δ B : ℝ}

theorem Window.transfer (h : Window (μ.prod p) JH.1 JH.2 (F ∘ Prod.fst) δ)
    (hy : Y ≤ mΩ) (ho : O ≤ mΩ)
    (hl : Y.comap (Prod.fst : Ω × D → Ω) ≤ JH.1) (hu : JH.1 ≤ Y.prod mD)
    (hz : O.comap (Prod.fst : Ω × D → Ω) ≤ JH.2)
    (hm : Measurable F) (hf : ∀ᵐ x ∂μ, |F x| ≤ 1)
    (d : ℕ) (hB : 0 ≤ B) (hw : Measurable[O] W) (hb : ∀ᵐ x ∂μ, |W x| ≤ B) :
    |(∫ a, μ[F^d | Y] a * W a ∂μ) -
      ∫ a, F a ^ d * W a ∂μ| ≤ (2*δ)*B := by
  have hp : MeasurePreserving Prod.fst (μ.prod p) μ := measurePreserving_fst
  have hv : Measurable[JH.2] (W ∘ Prod.fst) := hw.comp ((comap_measurable Prod.fst).mono hz le_rfl)
  have h₁ : ∀ᵐ a ∂μ.prod p, |(F ∘ Prod.fst) a| ≤ 1 :=
    hp.quasiMeasurePreserving.ae hf
  have h₂ : ∀ᵐ a ∂μ.prod p, |(W ∘ Prod.fst) a| ≤ B :=
    hp.quasiMeasurePreserving.ae hb
  have h₃ : Integrable (F^d) μ := by
    refine (integrable_const (μ := μ) (1:ℝ)).mono'
      (hm.pow_const d).aestronglyMeasurable (hf.mono fun a ha => ?_)
    rw [Real.norm_eq_abs,Pi.pow_apply,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) ha
  have ht := pad_condition (JH := JH) p hy hl hu h₃
  have hn : Measurable (μ[F^d | Y]) := stronglyMeasurable_condExp.measurable.mono hy le_rfl
  rw [← pad_integral (μ := μ) (F := fun a => μ[F^d | Y] a * W a) p (hn.mul (hw.mono ho le_rfl)),
    ← pad_integral (μ := μ) (F := fun a => F a ^ d * W a) p ((hm.pow_const d).mul (hw.mono ho le_rfl))]
  have he : (∫ a, μ[F^d | Y] a.1 * W a.1 ∂μ.prod p) =
      ∫ a, (μ.prod p)[(F ∘ Prod.fst)^d | JH.1] a * W a.1 ∂μ.prod p :=
    integral_congr_ae (ht.mul (EventuallyEq.rfl (f := W ∘ Prod.fst)))
  rw [he]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hx,hz',hr,h₄,h₅,h₆,h₇⟩ := h
  rw [h₄]
  rw [h₅] at hv
  exact power_condition hx hz' hr h₇ h₆ h₁ d hB hv h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring
end
