module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Opening.Access
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Opening.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Rounds

/-! The first spatial power for all moment orders.
The common bound on the mixed separation error is fixed before the
alphabet, the observation rule and the physical widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open MeasureTheory Filter Reference NonGaussian
open Carrier.Tier (Route)
open Recovery.Letter (Word)
open Meet (PositiveScale)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem opening (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η₀ > (0:ℝ), ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
      [MeasurableSingletonClass A] {l : Filter ℕ} {w : ℕ → ℝ} {m : ℕ}
      {p q : ℕ → ℤ → Letters A} {b : ℕ} (r : Route A (Word A b)) {η κ α D : ℝ} (e : A ≃ A),
    1 ≤ b → 0 < η → η ≤ η₀ → 0 < κ → 0 < α → 0 < D → PositiveScale l w →
    Opening.Access ν r η κ α D e l w m p q → Reflect.ThinWindow l w m p q →
    ∃ τ > (0:ℝ), Initial l w m p q τ := by
  obtain ⟨η₀,hη₀,hc⟩ := Trace.cover_mixed hν
  obtain ⟨γ,hγ,hγ',h⟩ := Trace.wash_rounds
  refine ⟨η₀,hη₀,?_⟩
  intro A _ _ _ _ l w m p q b r η κ α D e hb hη hη' hκ hα hD hw hu ht
  refine Opening.result hw hu ht hγ hγ' ?_ ?_
  · intro y v ε M a g hε hM ha
    exact hc b hb r hη hη' hκ hα hD y v ε g.positive g.width hε g.small g.narrow M hM a ha
  intro y v ε M t g hs C hC J
  obtain ⟨δ,hδ,_,hstep⟩ := h y v g.positive g.quarter g.thin C ε J M t hC hs.loss.le hs.order
    hs.rounds hs.total
  filter_upwards [Trace.close_to_zero hδ] with d hd p q n K
  exact hstep ν hν e p q d n (Opening.inner d y) (Opening.outer d y v) K hd.1 hd.2.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
