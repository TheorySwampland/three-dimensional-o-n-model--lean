module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Smaller
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Shift

/-! The positive comparison threshold is chosen once, before the
restart schedule. Every subfilter uses the original physical track. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter MeasureTheory Reference
open Carrier.Spin.Run (Aligned)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Radial.Magnetic.Actual (Linked)
open Meet (PositiveScale)
open Reflect.Actual (Outcome)
open Report (layers Track)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m M : ℕ} {K : Channel (width m) A} {q : Letters A}
    {l l₀ : Filter ℕ} {w : ℕ → ℝ} {y : ℕ → Letters A} {Z : Detector A X}
    {φ : Group3 →* Equiv.Perm A} {r : Carrier.Tier.Route A (Word A m)} {κ : ℝ}
    {p : ℕ → ℤ → Letters A}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {δ ε : ℝ}

theorem Registered.shared (h : Registered ν K φ r q l₀ y Z ε δ)
    (hc : Meet.Mixing.Interior K) (ht : Sampling K q l₀ w κ y) :
    ∃ (g : ℕ → ∀ j, Word A j → ℝ) (b : ℝ) (hb : 0 < b),
      b ≤ κ ∧ Sampling K q l₀ w b y ∧
      ∀ μ : Carrier.Balance.Schedule, ComparisonData ν hc φ r q l₀ y Z ε δ hb μ w g := by
  obtain ⟨_,g,k,hk,hs⟩ := h
  have hb := lt_min ht.positive hk
  exact ⟨g,min κ k,hb,min_le_left _ _,ht.smaller hb (min_le_left _ _),
    fun μ => hs hb (min_le_right _ _) μ w ht.speed ht.reserve⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
