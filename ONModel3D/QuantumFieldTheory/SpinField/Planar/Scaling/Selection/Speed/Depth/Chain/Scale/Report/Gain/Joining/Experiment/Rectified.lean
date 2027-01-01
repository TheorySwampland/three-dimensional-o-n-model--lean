module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Charted

/-! The group action only compares the price at a site with its rotated value. Distinct sites in the same rectangle may carry different prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment

open Critical Filter MeasureTheory Reference
open Spherical.Atlas (Resolution origin embed)
open Recovery.Letter (Word)
open Translation.Placement (Beyond Outer Decoder Index install)
open Reading (groupedReader)
open Equator.Rigid (normalizedLaw)
open scoped Classical Topology

open NonGaussian
open Recovery.Letter.Restart.Symmetry (Group3 digit)
open Carrier.Spin (carryWord)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Translation (Tilt)
open Domain (rectangle)

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {S : LatticeFamily} {p : RealTest} {c : Spacing} {m L : ℕ} {Δ : ℝ}
    {T : ℕ → Tilt (Word A m)} {s : ℕ → ℕ}
    {β : Group3 →* Equiv.Perm A} {V W : Reader A} {K : Channel (width m) A}
    {κ η τ : ℝ} {r : Carrier.Tier.Route A (Word A m)}
    {w : ℕ → Letters A} {hν : IsFreeBoundaryState betaChi ν}

structure Rectified (Q : FieldLaw 2) (W : Reader A) (Δ : ℝ) (β : Group3 →* Equiv.Perm A)
    (s : ℕ → ℕ) (T : ℕ → Tilt (Word A m)) (τ : ℝ) : Prop where
  zone : ∀ n, (T n).zone = box (s n)
  base : ∀ n, (T n).base = (groupedReader W Δ m).sensor.draw (normalizedLaw Q)
  turn : ∀ g, ∀ᶠ n in atTop, ∀ i : ↥(box (s n)), ∀ x,
    (1+(T n).u (digit g.1 (s n) i).val (carryWord β g m x) τ).re =
      (1+(T n).u i.val x τ).re

theorem Rectified.charted (h : Rectified Q W Δ β s T τ)
    (b : Visits hν S p Q Δ c L β K V W r w κ η) (R : Resolution) :
    Charted b (rectangle Q W Δ m b.probes.final R s) T τ := by
  refine ⟨fun n => (h.zone n).trans (Domain.unit_zone ..).symm,?_,h.turn,?_⟩
  · intro n
    rw [Domain.rectangle_read]
    exact h.base n
  exact fun _ => .of_forall fun _ i hi => (Domain.no_beyond _ _ _ i hi).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
