module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Control

/-! Use the common lower bound for every fixed point and every
layer. The initial comparison and the detector estimate must use
the same scale as the two tracks. -/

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

structure Sampling (K : Channel (width m) A) (q : Letters A) (l₀ : Filter ℕ)
    (w : ℕ → ℝ) (κ : ℝ) (y : ℕ → Letters A) : Prop where
  positive : 0 < κ
  fixed : K.push q = q
  lower : ∀ v, K.push v = v → Lower v κ
  speed : PositiveScale l₀ w
  reserve : Reserve l₀ w
  track : ∀ {l}, l ≤ l₀ → ∀ k, Track l w K q (fun i => layers y (i+k)) κ

omit [Nonempty A] in
theorem Sampling.link (h : Sampling K q l₀ w κ y)
    (hl : l ≤ l₀) (hM : 0 < M) (hp : Track l w K q p κ)
    (hdata : Improve l w M Z p (layers y) ∧ Outcome l w M p (layers y)) :
    Linked l w M K q κ Z p (layers y) :=
  ⟨hp,h.track hl 0,h.positive,h.lower q h.fixed,
    ⟨h.speed.pos.filter_mono hl,h.speed.zero.mono_left hl⟩,hM,hdata.2.2,hdata.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
