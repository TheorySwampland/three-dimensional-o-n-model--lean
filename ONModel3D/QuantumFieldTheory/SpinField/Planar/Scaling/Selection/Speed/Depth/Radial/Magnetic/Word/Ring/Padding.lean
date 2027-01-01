module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Measured

/-! An independent private fill of the hidden part of a record
leaves every original conditional expectation unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ProbabilityTheory

variable {Ω D : Type} {Y O : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [mD : MeasurableSpace D]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : Measure D} [IsProbabilityMeasure p]
    {JH : MeasurableSpace (Ω × D) × MeasurableSpace (Ω × D)}
    {F W : Ω → ℝ} {δ B : ℝ}

theorem pad_condition (p : Measure D) [IsProbabilityMeasure p] (hy : Y ≤ mΩ)
    (hl : Y.comap (Prod.fst : Ω × D → Ω) ≤ JH.1) (hu : JH.1 ≤ Y.prod mD) (hf : Integrable F μ) :
    (μ[F | Y]) ∘ Prod.fst =ᵐ[μ.prod p] (μ.prod p)[F ∘ Prod.fst | JH.1] := by
  have hj := hu.trans (MeasurableSpace.prod_mono hy le_rfl)
  have hm : Measurable[JH.1] (μ[F | Y] ∘ Prod.fst) :=
    stronglyMeasurable_condExp.measurable.comp ((comap_measurable Prod.fst).mono hl le_rfl)
  have hi : Integrable (μ[F | Y] ∘ Prod.fst) (μ.prod p) := integrable_condExp.comp_fst p
  have ht : Integrable (F ∘ Prod.fst) (μ.prod p) := hf.comp_fst p
  refine ae_eq_condExp_of_forall_setIntegral_eq hj ht (fun _ _ _ => hi.integrableOn)
    (fun s hs _ => ?_) hm.stronglyMeasurable.aestronglyMeasurable
  have h := hj _ hs
  rw [← integral_indicator h,← integral_indicator h,
    integral_prod_symm _ (hi.indicator h),integral_prod_symm _ (ht.indicator h)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  let t := (fun x => (x,y)) ⁻¹' s
  have h₀ : MeasurableSet[Y] t := measurable_prodMk_right (hu _ hs)
  have he (G : Ω → ℝ) : (fun x => s.indicator (G ∘ Prod.fst) (x,y)) = t.indicator G := by
    funext x
    by_cases hx : (x,y) ∈ s <;> simp [Set.indicator,t,hx]
  dsimp only
  rw [he,he,integral_indicator (hy _ h₀),integral_indicator (hy _ h₀)]
  exact setIntegral_condExp hy hf h₀

omit [IsProbabilityMeasure μ] in
theorem pad_integral (p : Measure D) [IsProbabilityMeasure p] (hF : Measurable F) :
    (∫ x, F x.1 ∂μ.prod p) = ∫ x, F x ∂μ := by
  have h : MeasurePreserving Prod.fst (μ.prod p) μ := measurePreserving_fst
  exact (integral_map h.aemeasurable hF.aestronglyMeasurable).symm.trans
    (congrArg (fun m => ∫ x, F x ∂m) h.map_eq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring
end
