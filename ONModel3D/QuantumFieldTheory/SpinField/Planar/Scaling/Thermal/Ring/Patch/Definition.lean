module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Harmonic

/-! Two separately wired sets in a finite zero-field XY graph. Unused
vertices carry independent Haar angles. Empty sets are allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch

open StatisticalMechanics.PhaseDiagram

variable {V E : Type} [DecidableEq V]

/-- The two roots are `none` and `some none`. -/
def root (A B : Finset V) (x : V) : Option (Option V) :=
  if x ∈ A then none else if x ∈ B then some none else some (some x)

variable [Fintype V] [Fintype E]

/-- Dot product of the two free root angles after wiring each endpoint. -/
def τ (g : NonGaussian.Bridge.Graph V E) (A B : Finset V) : ℝ :=
  XY.fourier (identify g (root A B)).charge g.coupling
    (XY.evaluation (none : Option (Option V)) / XY.evaluation (some none))

theorem nonneg (g : NonGaussian.Bridge.Graph V E) (A B : Finset V) : 0 ≤ τ g A B :=
  XY.fourier_nonneg _ g.nonneg _

theorem le_one (g : NonGaussian.Bridge.Graph V E) (A B : Finset V) : τ g A B ≤ 1 :=
  XY.Current.fourier_le_one _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch
