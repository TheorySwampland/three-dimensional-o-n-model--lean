module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run.Entry

/-! The high moment estimates are uniform in the selected
history, including when the input clipping order is changed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run

open Filter Finset MeasureTheory Reference
open Selection.Meet.Reading (Hilbert)
open Recovery.Layer.Band (Tree.Visits)
open Recovery.Layer.Band.Tree (power)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Sweep (History)
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype I] {m : ℕ} {ν : ProbabilityMeasure Ω} {U : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {q : ℕ → Letters A}

theorem moments (I : Type) [Fintype I] (hν : IsFreeBoundaryState betaChi ν)
    {H : ℝ} (hH : 0 < H) (hp : Pin H) :
    ∃ δ₀ > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [Nonempty A] {m : ℕ} {U : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
      {q : ℕ → Letters A} (Y : Measurement I ν U β q),
      Y.δ ≤ δ₀ → 2*((width m:ℝ)^3*H*Y.η) ≤ 1 → Moments Y := by
  obtain ⟨δ₁,hδ₁,hlo⟩ := Stage.low_decay (I := I) hν hH hp
  obtain ⟨δ₂,hδ₂,hhi⟩ := Stage.recorded_decay (I := I) hν hH hp
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro A _ _ _ _ m U β q Y hδ hη k hk
  obtain ⟨d,hd,D,hD,hl⟩ := hlo m Y.amplitude k hk Y.κ Y.positive
  obtain ⟨d',hd',D',hD',ρ,hρ,hu⟩ := hhi m Y.amplitude k hk Y.κ Y.positive
  refine ⟨d,hd,D,hD,d',hd',D',hD',ρ,hρ,?_⟩
  intro a n E ha he h
  obtain ⟨s,W,g,_⟩ := ha
  obtain ⟨_,_,_,Z,hx⟩ := he.expansion
  constructor
  · exact hl g (hδ.trans (min_le_left _ _)) hη (Λ := E.Λ) he.reads (fun i _ => Y.even (a+i))
      (fun i _ => Y.support (a+i))
  exact hu g (hδ.trans (min_le_right _ _)) hη (Λ := E.Λ) he.reads (fun i _ => Y.even (a+i)) Y.flat
    (M := E.history.M) (L := E.history.L) (b := E.history.b) (W := E.history.W) (Z := Z)
    he.kernel hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run
