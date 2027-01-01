module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Extra

/-! The padded comparison space can differ from one observed leg
to the next. All mixed products still belong to one law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ProbabilityTheory

variable {Ω D : Type} {Y O : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [mD : MeasurableSpace D]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : Measure D} [IsProbabilityMeasure p]
    {JH : MeasurableSpace (Ω × D) × MeasurableSpace (Ω × D)}
    {F W : Ω → ℝ} {δ B : ℝ}

def Padded (μ : Measure Ω) [IsProbabilityMeasure μ] (Y O : MeasurableSpace Ω)
    (F : Ω → ℝ) (δ : ℝ) :=
  let : MeasurableSpace Ω := mΩ
  ∃ (D : Type) (m : MeasurableSpace D) (p : Measure D) (_ : IsProbabilityMeasure p)
    (J H : MeasurableSpace (Ω × D)),
      let : MeasurableSpace (Ω × D) := mΩ.prod m
      Window (μ.prod p) J H (F ∘ Prod.fst) δ ∧
      Y.comap (Prod.fst : Ω × D → Ω) ≤ J ∧ J ≤ Y.prod m ∧
      O.comap (Prod.fst : Ω × D → Ω) ≤ H

theorem shrink {I : Type} {V : I → Ω → ℝ} {Y O : I → MeasurableSpace Ω}
    (hd : 0 ≤ δ) (h : ∀ i, Padded μ (Y i) (O i) (V i) δ)
    (hi : ∀ i, Y i ≤ mΩ) (he : ∀ i, O i ≤ mΩ)
    (hv : ∀ i, ∀ᵐ x ∂μ, |V i x| ≤ 1)
    (hy : ∀ i j, j ≠ i → Y j ≤ O i)
    (ho : ∀ i j, j ≠ i → Measurable[O i] (V j))
    (hm : ∀ i, Measurable (V i)) :
    Meet.Marker.Ring μ Y O V 1 (2*δ) := by
  refine ⟨le_rfl,mul_nonneg zero_le_two hd,hi,he,hy,ho,hm,hv,?_⟩
  intro i d _ B hB W hW hb
  obtain ⟨D,m,p,_,J,H,hw,hl,hu,hz⟩ := h i
  let : MeasurableSpace (Ω × D) := mΩ.prod m
  exact hw.transfer (JH := (J,H)) (hi i) (he i) hl hu hz (hm i) (hv i) d hB hW hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring
end
