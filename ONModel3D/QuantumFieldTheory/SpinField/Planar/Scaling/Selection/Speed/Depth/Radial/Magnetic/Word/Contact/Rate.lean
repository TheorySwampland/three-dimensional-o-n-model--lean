module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Measured
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Secant

/-! Evaluate the two analytic inputs of the physical renewal on the
uncorrected table and the derivative of its measured displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

open Filter Asymptotics Module Meet Selection.Path Selection.Path.Series Network
open Move Secant
open scoped Topology

variable {ι κ : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {r : ℕ} {F : Flow.Frame κ} {N : Flow.Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {B : F.Solvable ι N r o V} {H Λ : Type*} [NormedAddCommGroup H]
    {u : Flow.Wide} {γ : ℝ}
    {l : Filter ℕ} {w : ℕ → ℝ} {d : ℕ → X} {z₀ z : ℕ → Table.Map F.Tone}
    {ρ : ℕ → X →L[ℝ] (Fin r → ℝ)} {Z : X → Table.Map F.Tone}
    {D : Basis (Fin r) ℝ X} {f : Fin r → MvPowerSeries (Fin r) ℂ}
    {h : X → H} {read : Λ → X} {step : Λ → Λ} {data : B.PeriodData}
    {p : Family ℕ X (Table.Map F.Tone)} {v : Family ℕ X X}

theorem rates_and_powers (hw : PositiveScale l w) (h₀ : Z 0 = F.slice o u.width)
    (hz : ∀ i, MvPowerSeries.constantCoeff (f i) = 0)
    (hf : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (f i)) = 0)
    (hZ : AnalyticAt ℝ Z 0) (hv : BoundedCoeff l v)
    (hc : Residue.Observations l D f w h Z read step p v)
    {a : FormalMultilinearSeries ℝ (Table.Map F.Tone) (Table.Map (ℕ × (ι × ι)))}
    {Q : FormalMultilinearSeries ℝ (X →L[ℝ] X) (Flow.Seq (X →L[ℝ] X))}
    (ha : HasFPowerSeriesAt (B.rates u) a (F.slice o u.width))
    (hQ : HasFPowerSeriesAt (period_power F.long) Q 0) :
    Evaluates l w p (B.rates u) (atTable a (F.slice o u.width) p) ∧
    Evaluates l w (derivative v) (period_power F.long) (atTable Q 0 (derivative v)) := by
  have ho := (hc.finite.first hz hf hZ 0).1
  rw [h₀] at ho
  have hd : Tendsto (fun n => origin (derivative v n)) l (𝓝 0) := by
    apply Series.operator_limit
    intro x
    simp only [derivative,origin_deriv,_root_.zero_apply]
    exact hc.drift.flat hz hf x 1 le_rfl
  exact ⟨Evaluates.field ha hc.bounded ho hw.zero,
    Evaluates.field hQ (bounded_deriv hv) hd hw.zero⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word
end
