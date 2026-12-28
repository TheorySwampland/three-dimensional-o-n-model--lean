module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Tail.Exponential

/-! The spatial tail of the terminal prediction. The terminal variable
can be the entire array. Its locally observed part need only generate
a sub-sigma-algebra, so the estimate is independent of any exhaustion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Tail

open MeasureTheory Stress.Fixed.Gap.Report
open Recovery.Layer.Band (Data)

theorem terminal :
    ∃ ε C c : ℝ, 0 < ε ∧ 0 < C ∧ 0 < c ∧
    ∀ {Ω U V Y : Type} [MeasurableSpace Ω] [MeasurableSpace U] [mV : MeasurableSpace V]
      [mY : MeasurableSpace Y] [StandardBorelSpace U] [StandardBorelSpace V] [Nonempty U] [Nonempty V]
      {μ : Measure Ω} [IsProbabilityMeasure μ] {x : Ω → U} {z : Ω → V} {R : Ω → Y}
      {m n : ℕ}, m ≤ n → Measurable x → Measurable z → Measurable R →
      mY.comap R ≤ mV.comap z → Data μ x z R m n ε →
      ∀ {B : ℝ} {f : U → ℝ}, Test f B →
        (∫ a, |(μ[f ∘ x | mV.comap z]) a - (μ[f ∘ x | mY.comap R]) a|^2 ∂μ) ≤
          (C * (1+(n:ℝ)) * Real.exp (-(c*((n:ℝ)-m))) * B)^2 := by
  obtain ⟨ε,C,c,hε,hC,hc,h⟩ := Recovery.Layer.Band.separation
  refine ⟨ε,Real.sqrt (2*C),c/2,hε,by positivity,half_pos hc,?_⟩
  intro Ω U V Y _ _ _ _ _ _ _ _ μ _ x z R m n hmn hx hz hR hl ht B f hf
  exact exponential hx hz hR hl hf hC (h hmn hx hz hR ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Tail
