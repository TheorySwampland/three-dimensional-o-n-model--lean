module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Visits
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Route

/-! The comparison and the chart experiment share a single route for every initial lattice radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Filter MeasureTheory Reference Stress Critical Meet
open NonGaussian (betaChi)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Invariant Arranged)
open Selection.Letter.Packet.Field
open Meet.Restart
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Selection.Letter.Period (StationaryCoordinates)
open Carrier.Spin.Run (Aligned Comparisons)
open Carrier.Tier (Route)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ} {c : Spacing} {m : ℕ}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}

structure Assembled {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p : RealTest)
    (c : Spacing) (v : Model Q Δ m A) (V : Reader A)
    (y : ℕ → ℕ → Letters A) (E : Detector A X) (ε η : ℝ) (r : Route A (Word A m)) : Prop where
  kernel : r.kernel = Meet.Terminal.rule v.interior 0
  aligned : ∀ L, Aligned ν v r (Chain.axis ν S p Q m L) (y L) E ε η
  visits : ∀ L, ∃ κ₀ > (0:ℝ), κ₀ ≤ 1 ∧ ∀ {κ : ℝ}, 0 < κ → κ ≤ κ₀ →
    Nonempty (Visits hν S p Q Δ c L v.U.letter v.K V v.W r (y L) κ η)

theorem Assembled.comparison {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {v : Model Q Δ m A} {V : Reader A} {y : ℕ → ℕ → Letters A}
    {E : Detector A X} {ε η : ℝ} {r : Route A (Word A m)}
    (h : Assembled hν S p c v V y E ε η r) :
    r.kernel = Meet.Terminal.rule v.interior 0 ∧
      ∀ L, Aligned ν v r (Chain.axis ν S p Q m L) (y L) E ε η :=
  ⟨h.kernel,h.aligned⟩
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
