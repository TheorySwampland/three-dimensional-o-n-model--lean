module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Fit.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Path.Lower

/-! One stronger error bound along a trail suffices for
the terminal letter and for all mixed reports. The bound is relaxed
without changing the underlying channels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit

open MeasureTheory
open Recovery.Letter (Sensor Word)
open UniqueCFT.Report (Law)
open Carrier.Tier (Trail Masks pair aux)
open scoped Classical

variable {F B Z : Type} [Fintype F]
    [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype Z] [Nonempty Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {L : ℕ} {δ ε : ℝ} {P : Sensor F 0 L} {K : F → Law B}

private theorem relax (hδε : δ ≤ ε) (w : Trail Z) (H : F → Law Z)
    (h : w.Ready P K H δ) : w.Ready P K H ε := by
  induction w with
  | last => exact fun S n hn v hv => (h S n hn v hv).trans hδε
  | next J t ih =>
    change Masks (pair P K H) (pair P K (aux H J)) δ ∧ t.Ready P K (aux H J) δ at h
    exact ⟨fun S n hn v hv => (h.1 S n hn v hv).trans hδε,ih _ h.2⟩

variable [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]

theorem start (hδε : δ ≤ ε) {w : Trail Z} {H : F → Law Z}
    (h : w.Start P K H δ) : w.Start P K H ε :=
  ⟨fun S n hn v hv => (h.1 S n hn v hv).trans hδε,relax hδε w H h.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit
end
