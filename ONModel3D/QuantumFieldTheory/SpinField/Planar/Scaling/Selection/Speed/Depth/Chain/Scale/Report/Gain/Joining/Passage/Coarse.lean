module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Source

/-! The floor can be decreased after choosing the complete
sequence of physical sensors. -/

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

theorem valid_steps {L : ℕ} {P : ∀ i, Recovery.Letter.Sensor A 0 (Chain.radius m L i)}
    (hl : l ≤ atTop) (hκ : 0 < κ) (hk : κ ≤ κ₀) (hε : ε ≤ δ)
    (hr : ∀ᶠ i in atTop, Reported ν (y i) (P i) κ₀ ε)
    (hs : ∀ᶠ i in l, P (i+1) = Tier.coarse (grouped (P i) m) (Meet.Terminal.rule hc 0) ∧
      r.Valid (grouped (P i) m) δ) :
    ∀ᶠ i in l, ValidStep ν hc r κ δ (y i) (y (i+1)) := by
  have hb := hr.mono fun _ hi => Tier.reported_mono hi hκ hk hε
  filter_upwards [hb.filter_mono hl,((tendsto_add_atTop_nat 1).eventually hb).filter_mono hl,hs]
    with i h₀ h₁ hv
  exact ⟨_,P i,P (i+1),h₀,h₁,hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive
end
