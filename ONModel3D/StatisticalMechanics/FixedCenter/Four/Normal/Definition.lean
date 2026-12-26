module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace.Bond
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! The complex plane has two independent real coordinates with common
variance v. The signs of the two orientations agree with Trace.bond.
See response/trace.md (3)–(5) and centerstep/stream.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal

open MeasureTheory ProbabilityTheory PhaseDiagram
open scoped ComplexConjugate ENNReal NNReal

variable {v s β : ℝ}

def gauss (v : ℝ) (a : ℂ) : Measure ℂ :=
  ((gaussianReal a.re v.toNNReal).prod
    (gaussianReal a.im v.toNNReal)).map Complex.measurableEquivRealProd.symm

def pdf (v : ℝ) (a z : ℂ) : ℝ := (2 * Real.pi * v)⁻¹ * Real.exp (-‖z-a‖^2/(2*v))

def dot (a : ℝ) (z w : ℂ) : ℂ :=
  ((Real.exp (-a) / 2 : ℝ) : ℂ) * (z * conj w) +
    ((Real.exp a / 2 : ℝ) : ℂ) * (conj z * w)

def center (β a : ℝ) (A D C : ℂ) : ℂ :=
  Complex.exp (dot 0 C A + dot a C D - ((β * (‖A‖^2 + ‖D‖^2)/2 : ℝ) : ℂ))

def branch (s a : ℝ) (A C Z : ℂ) : ℂ :=
  Complex.exp (dot a (C * (Z - 1)) A - ((s * ‖C‖^2 * ‖A‖^2/2 : ℝ) : ℂ))

def localMean (s : ℝ) (A C : ℂ) := 1 + (s : ℂ) * A * conj C

def radial : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity (fun r => ENNReal.ofReal (2 * Real.pi * r))

def polar (p : ℝ × Circle) : ℂ := (p.1 : ℂ) * p.2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal
end
