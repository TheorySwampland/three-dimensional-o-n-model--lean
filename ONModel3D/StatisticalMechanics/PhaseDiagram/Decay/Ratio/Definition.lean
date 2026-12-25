module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Complex

/-! The defect of two outer legs at a common source, the reading of three legs
and the Laplace windows of non-gaussianity/summable/interval.md and
triangle.md. Windows and tables are those of the module `Duration`, the lattice
Laplacian and the transverse flux those of the module `Radial`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio

open MeasureTheory
open Duration (Window window windowed two)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped ComplexConjugate

variable {N : ℕ+}

/-- The form `S_p(f, g)`. -/
def defect (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (p f g : Window) : ℝ :=
  two i j ν p f * two i j ν p g - windowed i j ν {p, p} {f, g} / 2

/-- The centred reading `Y_d` of two equal positive legs and one negative leg. -/
def word (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (p d : Window)
    (σ : SpinConfiguration N) : ℂ :=
  window i j p σ ^ 2 * conj (window i j d σ) / 2 - (two i j ν p d : ℂ) * window i j p σ

/-- The mean of `U` against the conjugate of a window. -/
def against (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (U : SpinConfiguration N → ℂ) (w : Window) : ℝ :=
  ∫ σ, (U σ * conj (window i j w σ)).re ∂ν.toMeasure

/-- The change of sign of the first coordinate. -/
def turn (x : Site) : Site := Function.update x 0 (-x 0)

/-- The part of an observable that is even in the first coordinate. -/
def evenPart (U : SpinConfiguration N → ℂ) (σ : SpinConfiguration N) : ℂ :=
  (U σ + U (σ ∘ turn)) / 2

/-- The even part of `U` against one spin at `y`. -/
def signal (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (U : SpinConfiguration N → ℂ) (y : Site) : ℝ :=
  ∫ σ, (evenPart U σ * conj (coord i j (σ y))).re ∂ν.toMeasure

/-- The even part of `U` against its own translate. -/
def own (ν : ProbabilityMeasure (SpinConfiguration N)) (U : SpinConfiguration N → ℂ)
    (y : Site) : ℝ :=
  ∫ σ, (evenPart U σ * conj (evenPart U fun x => σ (x + y))).re ∂ν.toMeasure

/-- The square of `U` reflected in the plane `n.ht = k`. For `n = .axis i` the height is
`2 * x i`, so this is the plane `x i = k / 2`. -/
def echo (ν : ProbabilityMeasure (SpinConfiguration N)) (U : SpinConfiguration N → ℂ)
    (n : Normal) (k : ℤ) : ℝ :=
  ∫ σ, (U σ * conj (U (σ ∘ n.mirror k))).re ∂ν.toMeasure

/-- The reflected squares in the six coordinate planes at distance `D`, in units of `1 / D`. -/
def sixfold (ν : ProbabilityMeasure (SpinConfiguration N)) (U : SpinConfiguration N → ℂ)
    (D : ℕ) : ℝ :=
  D * ∑ k : Fin 3, (echo ν U (.axis k) (2 * D) + echo ν U (.axis k) (-(2 * D)))

/-- The window `w_j`, the lattice Laplacian of a cutoff equal to one half near the origin. -/
def wave (j : ℕ) : Window :=
  ∑ x ∈ box (2 ^ (j + 2)), Finsupp.single x (Radial.lap (fun y => Radial.cutoff (2 ^ j) y / 2) x)

/-- The single step `X_j`. -/
def step (j : ℕ) : Window := wave (j + 1) - wave j

/-- A probability on the sites of a box. -/
structure IsSource (p : Window) (r : ℕ) : Prop where
  nonneg : 0 ≤ p
  total : p.sum (fun _ a => a) = 1
  support : p.support ⊆ box r

/-- The normalized amplitude `u_j` of the second charge. -/
def relative (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (n : ℕ) : ℝ :=
  double i j ν (2 ^ n) / (√2 * axial i j ν (2 ^ n))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio
end
