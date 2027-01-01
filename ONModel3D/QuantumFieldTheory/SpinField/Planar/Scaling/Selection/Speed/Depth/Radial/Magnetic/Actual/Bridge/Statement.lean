module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Shift

/-! A single expansion for all visiting subfilters. It applies
to the adjacent law as well as every stationary law supplied by
the same comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge

open Filter Finset Reference MeasureTheory Asymptotics
open Meet (PositiveScale window depth)
open Meet.Trajectory (Position)
open Meet.Reading (positive)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report (layers gap)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Along ValidStep)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Update (Layers)
open Critical
open Selection.Letter.Packet.Field (Model)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m n L N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {r : Route A (Word A m)}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l g : Filter ℕ} {w J : ℕ → ℝ}
    {S R a : ℕ → ℕ} {P : ℕ → ℤ → Letters A} {Z : ℕ → Letters A}
    {F G : ℕ → ℤ → Layers A} {D : Detector A X} {v : Letters A}
    {Q : FieldLaw 2} {Δ : ℝ}


open Chain.Scale.Report.Gain.Joining.Passage (Sampling ComparisonData MeasuredPair StationaryPair)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (spreadLayers Exchange valid_along)
open Chain.Scale.Cap.Physical (Stationary)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open NonGaussian MvPowerSeries

variable {V : Model Q Δ m A} {f : ℕ → Layers A} {c : ℝ}
    {T : LatticeFamily} {p : RealTest}
    {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}


def Compares (V : Model Q Δ m A) (D : Detector A X) (g : Filter ℕ) (w : ℕ → ℝ)
    (Z : ℕ → Letters A) (hκ : 0 < κ) (μ : Schedule) (r : Route A (Word A m))
    (f : ℕ → Layers A) (χ : ∀ s, ℕ → X → Reverse.Row A (S s)) : Prop :=
  ∀ {l : Filter ℕ} [l.NeBot], l ≤ g → ∀ {n : ℕ}, 0 < n →
    (∃ h : Linked l w n V.K V.q κ D (fun i => layers Z (i+1)) (layers Z),
      Ray.Fits h χ ∧ MeasuredPair V.U.letter l w n D (fun i => layers Z (i+1))
        (fun i => spreadLayers f (i+1)) Z f) ∧
    ∀ {z : ℕ → Letters A} (h : Linked l w n V.K V.q κ D (fun i _ => z i) (layers Z)),
      StationaryPair V.U.letter V.K hκ μ r l w n D z Z f → Ray.Fits h χ

def Result (st : Stationary V) (g : Filter ℕ) (w : ℕ → ℝ)
    (Z : ℕ → Letters A) (hκ : 0 < κ) (μ : Schedule) (r : Route A (Word A m))
    (f : ℕ → Layers A) : Prop :=
  ∃ (S : ℕ → ℕ) (χ : ∀ s, ℕ → ↥(fixedEigen V.system V.orthogonal 3) → Reverse.Row A (S s)),
    Ray.Aligned g (layers Z) st.setup.orthonormalBasis.toBasis st.coordinates.detector
      (fun t => subst st.coordinates.inverse (Letter.Center.Test.words V.estimates st.setup.dynamics.Q t))
      χ ∧ Compares V st.coordinates.detector g w Z hκ μ r f χ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge
end
