module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Link

/-! Apply the comparison with the next lattice level at any positive
order. No choices are needed after restricting the two tracks. -/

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

theorem Sampling.restart {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hc : Meet.Mixing.Interior K} {δ ε k : ℝ} {hk : 0 < k}
    {μ : Carrier.Balance.Schedule} {g : ℕ → ∀ j, Word A j → ℝ}
    (h : Sampling K q l₀ w κ y) (ha : ComparisonData ν hc φ r q l₀ y Z ε δ hk μ w g)
    (hl : l ≤ l₀) (hM : 0 < M) :
    Linked l w M K q κ Z (fun i => layers y (i+1)) (layers y) ∧
    MeasuredPair φ l w M Z (fun i => layers y (i+1))
      (fun i => Carrier.Spin.Drive.spreadLayers g (i+1)) y g := by
  have hh := ha.advance hl hM h.positive (h.lower q h.fixed) (h.track hl 1) (h.track hl 0)
  exact ⟨h.link hl hM (h.track hl 1) hh.1,hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
