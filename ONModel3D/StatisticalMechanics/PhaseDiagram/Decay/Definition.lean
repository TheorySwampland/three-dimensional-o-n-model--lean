module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Susceptibility
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Disc

/-! Two-point functions of the powers of one planar coordinate, the axial
amplitudes on dyadic scales and the records of the second charge,
non-gaussianity/summable/vanish.md and strict.md. All statements are made for
a boundary state: a stationary pure isotropic Gibbs state of zero
magnetization whose two-point function is not summable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge (coord)

variable {N : ℕ+}

/-- The site at distance `R` from the origin on the first axis. -/
def axis (R : ℕ) : Site := Pi.single 0 (R : ℤ)

/-- The two-point function of the `k`-th power of `z = s i + I s j`. -/
def charge (i j : Fin N) (k : ℕ) (ν : ProbabilityMeasure (SpinConfiguration N)) (x : Site) : ℝ :=
  (∫ σ, coord i j (σ 0) ^ k * (starRingEnd ℂ) (coord i j (σ x)) ^ k ∂ν.toMeasure).re

/-- The ordinary axial two-point function `g R`. -/
def axial (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) : ℝ :=
  charge i j 1 ν (axis R)

/-- The amplitude `b R`, whose square is the axial two-point function of `z ^ 2`. -/
def double (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) : ℝ :=
  Real.sqrt (charge i j 2 ν (axis R))

/-- The infrared amplitude `2 ^ n * g (2 ^ n)`. -/
def amplitude (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (n : ℕ) : ℝ :=
  2 ^ n * axial i j ν (2 ^ n)

/-- A scale at which `r ^ ρ * b r` is comparable with all its earlier values. -/
def IsRecord (b : ℕ → ℝ) (ρ C : ℝ) (R : ℕ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → l ≤ R → b l ≤ C * ((R : ℝ) / l) ^ ρ * b R

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay
end
