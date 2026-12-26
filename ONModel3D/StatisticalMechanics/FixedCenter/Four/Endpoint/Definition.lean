module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar.Marginal
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream.History

/-! The relative change from an ordinary bond to a tilted bond, evaluated
on the local coordinate of a terminal observation. This is the factor in
the first plane of the finite mesh in centerstep/stream.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint

open MeasureTheory Finset Four.Stream
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {s Δ β t p B : ℝ} {A C D : ℂ}

def q (t : ℝ) (A C Z : ℂ) : ℂ :=
  Complex.exp (Normal.dot (-t) (C*Z) A - Normal.dot 0 (C*Z) A)

abbrev increment (s : ℝ) (D : ℂ) := Normal.gauss s ((s:ℂ) * D)

abbrev law (s : ℝ) (D : ℂ) := Normal.gauss s (1 + (s:ℂ) * D)

def rate (p t : ℝ) := p * (Real.cosh t - 1)

def cost (p : ℝ) := p * Real.cosh 1 + (p * Real.cosh 1)^2 / 2

variable {N : ℕ+} {V E : Type}

def mark [Fintype E] (G : Graph N V E) (u : E → ℝ) (r : Base N V E) (Y : Branch E → ℂ) :=
  ∏ i, G.factor u r Y i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint
end
