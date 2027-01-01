module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Covariance

/-! Keep the actual observation of each last ring. A TV estimate
for that key, its inner statistic and its exterior suffices for
every simultaneous raw ring test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring

open MeasureTheory ProbabilityTheory Filter
open Stress.Fixed.Gap.Report (Test error)
open scoped Classical ProbabilityTheory

variable {Ω I : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : I → Ω → ℝ} {δ : ℝ} {Y O : I → MeasurableSpace Ω}

def Window (μ : Measure Ω) [IsProbabilityMeasure μ] (Y O : MeasurableSpace Ω)
    (v : Ω → ℝ) (δ : ℝ) :=
  let : MeasurableSpace Ω := mΩ
  ∃ (U Z D : Type) (_ : MeasurableSpace U) (_ : MeasurableSpace Z)
    (m : MeasurableSpace D) (_ : StandardBorelSpace U) (_ : StandardBorelSpace Z)
    (_ : Nonempty U) (_ : Nonempty Z)
    (x : Ω → U) (z : Ω → Z) (r : Ω → D),
    Measurable x ∧ Measurable z ∧ Measurable r ∧
    Y = m.comap r ∧ O = (inferInstance : MeasurableSpace Z).comap z ∧
    Measurable[(inferInstance : MeasurableSpace U).comap x] v ∧
    Stress.Fixed.Gap.Report.error μ x z r ≤ δ

theorem measured (hd : 0 ≤ δ) (h : ∀ i, Window μ (Y i) (O i) (V i) δ)
    (hv : ∀ i, ∀ᵐ x ∂μ, |V i x| ≤ 1)
    (hy : ∀ i j, j ≠ i → Y j ≤ O i)
    (ho : ∀ i j, j ≠ i → Measurable[O i] (V j)) :
    Meet.Marker.Ring μ Y O V 1 (2*δ) := by
  refine ⟨le_rfl,mul_nonneg zero_le_two hd,?_,?_,hy,ho,?_,hv,?_⟩
  · intro i
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hr,he,_⟩ := h i
    exact he.trans_le hr.comap_le
  · intro i
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hz,_,_,he,_⟩ := h i
    exact he.trans_le hz.comap_le
  · intro i
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hx,_,_,_,_,he,_⟩ := h i
    exact he.mono hx.comap_le le_rfl
  intro i d _ B hB W hW hb
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hx,hz,hr,h₁,h₂,hm,he⟩ := h i
  rw [h₁]
  rw [h₂] at hW
  exact power_condition hx hz hr he hm (hv i) d hB hW hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring
end
