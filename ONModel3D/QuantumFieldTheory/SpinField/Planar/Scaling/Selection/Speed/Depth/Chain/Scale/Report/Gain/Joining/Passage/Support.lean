module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Actual

/-! The adjacent reports and the mixed disclosure estimate must
refer to one and the same physical sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive

open Filter MeasureTheory Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (grouped combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Tier (Route)

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : Route A (Word A m)}
    {l l₀ : Filter ℕ} {κ κ₀ δ ε : ℝ} {y : ℕ → Letters A} {w : ℕ → ℝ}

def ValidStep (ν : ProbabilityMeasure (SpinConfiguration 2)) (hc : Meet.Mixing.Interior K)
    (r : Route A (Word A m)) (κ δ : ℝ) (p q : Letters A) : Prop :=
  ∃ (L : ℕ) (P : Recovery.Letter.Sensor A 0 L) (O : Recovery.Letter.Sensor A 0 (combine m L)),
    Reported ν p P κ δ ∧ Reported ν q O κ δ ∧
    O = Tier.coarse (grouped P m) (Meet.Terminal.rule hc 0) ∧ r.Valid (grouped P m) δ

theorem valid_along (h : ∀ᶠ i in l₀, ValidStep ν hc r κ δ (y i) (y (i+1)))
    (hw : Meet.PositiveScale l₀ w) (hr : Reserve l₀ w) (hl : l ≤ l₀) (ht : l₀ ≤ atTop) :
    Along l w fun n j => ValidStep ν hc r κ δ (Report.layers y n j) (Report.layers y n (j+1)) :=
  Along.actual (P := fun i j => ValidStep ν hc r κ δ (y i) (y j)) h hw hr hl ht 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive
end
