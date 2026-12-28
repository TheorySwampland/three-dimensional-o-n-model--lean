module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Tail.Exponential

/-! The spatial estimate survives finite-window convergence of the
joint laws. The limiting conditioning events may have zero probability. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Tail

open MeasureTheory Stress.Fixed.Gap.Report
open Recovery.Layer.Band (Approximated separation_of_approximation)

/-- The local record may be any measurable function of the complete
terminal array, including a restriction of that array to a cube. -/
theorem limit :
    ∃ ε C c : ℝ, 0 < ε ∧ 0 < C ∧ 0 < c ∧
    ∀ {E U A Y : Type} [MeasurableSpace E] [MeasurableSpace U] [MeasurableSpace A]
      [mY : MeasurableSpace Y] [StandardBorelSpace U] [StandardBorelSpace A]
      [Nonempty U] [Nonempty A] [Finite U] [Finite Y] [MeasurableSingletonClass Y] [Finite A]
      {μ : Measure E} [IsProbabilityMeasure μ] {x : E → U} {z : E → Site → A} {R : E → Y}
      {m n : ℕ}, m ≤ n → Measurable x → Measurable z → Measurable R →
      mY.comap R ≤ MeasurableSpace.comap z inferInstance →
      Approximated μ x z R m n ε →
      ∀ {B : ℝ} {f : U → ℝ}, Test f B →
        (∫ a, |(μ[f ∘ x | MeasurableSpace.comap z inferInstance]) a -
          (μ[f ∘ x | mY.comap R]) a|^2 ∂μ) ≤
          (C * (1+(n:ℝ)) * Real.exp (-(c*((n:ℝ)-m))) * B)^2 := by
  obtain ⟨ε,C,c,hε,hC,hc,h⟩ := separation_of_approximation
  refine ⟨ε,Real.sqrt (2*C),c/2,hε,by positivity,half_pos hc,?_⟩
  intro E U A Y _ _ _ _ _ _ _ _ _ _ _ _ μ _ x z R m n hmn hx hz hr hl ht B f hf
  exact exponential hx hz hr hl hf hC (h hmn hx hz hr ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Tail
