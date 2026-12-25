module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Source
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The lattice kernels of non-gaussianity/arrival/radial.md: the inserted
Laplacian, its dyadic energy, the transverse flux, the volume fourth-order
deficit and the truncated second moment. Radii are supremum norms, the
smooth cutoff is a function of the Euclidean square. The box ratios of the
page are fixed, since the geometric weights absorb a bounded shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial

open MeasureTheory
open Infrared (step)

variable {N : ℕ+}

/-- The positive lattice Laplacian of a function. -/
def lap (f : Site → ℝ) (x : Site) : ℝ :=
  ∑ k : Fin 3, ((f x - f (x + step k)) + (f x - f (x - step k)))

/-- The largest coordinate. -/
def rad (x : Site) : ℕ := Finset.univ.sup fun k => (x k).natAbs

/-- The site with first coordinate `t` and transverse coordinates `y`. -/
def slice (t : ℕ) (y : ℤ × ℤ) : Site := ![(t:ℤ), y.1, y.2]

/-- The squared shell energy `e j ^ 2`. -/
def excess (G : Site → ℝ) (j : ℕ) : ℝ :=
  if j < 6 then 1 else ((4:ℝ)^j)⁻¹ + 32^j * lap (lap G) (axis (2^(j-3)))

/-- The transverse flux through the layers `2 ^ j` and `2 ^ (j+1)`. -/
def flux (G : Site → ℝ) (j : ℕ) : ℝ :=
  (∑' y : ℤ × ℤ, (G (slice (2^j) y) - G (slice (2^(j+1)) y))) / 2^j

/-- The Euclidean square. -/
def square (x : Site) : ℝ := ∑ k, (x k : ℝ)^2

/-- A smooth cutoff, one for `|x| ≤ R` and zero for `|x| ≥ 2 R`. -/
def cutoff (R : ℝ) (x : Site) : ℝ := Real.smoothTransition ((4 - square x / R^2) / 3)

/-- The truncated second moment `Q j` of the twice inserted kernel. -/
def moment (G : Site → ℝ) (j : ℕ) : ℝ :=
  ∑ x ∈ box (2^(j+1)), lap (lap G) x * (square x * cutoff (2^j) x)

/-- The real component `i` summed over a box. -/
def boxField (i : Fin N) (r : ℕ) (σ : SpinConfiguration N) : ℝ :=
  ∑ x ∈ box r, (σ x).val i

/-- The deficit of the fourth moment of a box in infrared units, `d j`. -/
def deficit (i : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (j : ℕ) : ℝ :=
  ((∫ σ, boxField i (2^j) σ ^ 2 ∂ν.toMeasure)^2 -
    (∫ σ, boxField i (2^j) σ ^ 4 ∂ν.toMeasure) / 3) / 1024^j

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial
end
