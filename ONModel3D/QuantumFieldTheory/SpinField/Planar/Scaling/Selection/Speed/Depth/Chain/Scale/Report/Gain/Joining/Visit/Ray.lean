module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ray.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ray.Stationary

/-! Use a single set of directions for each degree, independently
of the visiting subfilter and its stationary test sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual

open Filter Module Reference Meet Meet.Reading Meet.Posterior Meet.Resolvent
open Chain.Scale.Report (Track gap)
open Chain.Scale Layer Residue Asymptotics
open UniqueCFT.Rigidity.Arc (complexSeries scalar)
open scoped Topology Chain.Scale.Nearby Classical

variable {A X ι : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [CompleteSpace X]
    {H : Type*} [NormedAddCommGroup H] {f : X → H}
    {k m : ℕ} {K : Channel k A} {D : Detector A X}
    {sensor : X → Reader A} {src : X → Source}
    {κ : ℝ} {l g : Filter ℕ} {w J : ℕ → ℝ} {z : ℕ → ℤ → Letters A}
    {F : ℕ → Row (Test.tests A) X} {r : Row (Test.tests A) X}
    {c : Letter.Pattern A → ℝ} {Y : (ι → ℝ) → Chain.Scale.Nearby.TableSpace A}

variable [l.NeBot] {p : Letter.Pattern A → MvPowerSeries ι ℝ}

variable {S : ℕ → ℕ} {G : ∀ j, ℕ → X → Reverse.Row A (S j)}

def directions (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (k : ℕ) : Word.Arm.Sampling X (k+1) :=
  Classical.choice (Word.Arm.sampling X (k+1))

def measured_rows (G : ∀ j, ℕ → X → Reverse.Row A (S j)) :=
  fun j => Ray.row (directions X) (G j)

omit [DecidableEq ι] [CompleteSpace X] [l.NeBot] in
theorem Ray.Aligned.expansion {b : Basis ι ℝ X} {q : Letters A}
    {y : ℕ → ℤ → Letters A}
    (ha : Ray.Aligned g z b D p G) (h : Linked l w m K q κ D y z)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : l ≤ g)
    (hf : Ray.Fits h G) :
    Row.Estimates l (size D y z w m) (measured_rows G) (gap D y z) h.change :=
  Ray.Fits.estimates h (directions X) ha.priced ha.graded hw hJ hl hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual
end
