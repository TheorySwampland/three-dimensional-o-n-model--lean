module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Fourier

/-! The scalar torus Laplacian, its lazy walk and the truncated potential.
The factor twelve is twice the degree of the cubic lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open StatMech.FrontierA

variable {k : ℕ}

def torusLaplace (f : DyadicTorus k → ℝ) (y : DyadicTorus k) : ℝ :=
  ∑ i : Fin 3, ((f y - f (y + isingTorusStep i)) + (f y - f (y - isingTorusStep i)))

def torusWalk (f : DyadicTorus k → ℝ) (y : DyadicTorus k) : ℝ :=
  f y - torusLaplace f y / 12

def torusPotential (n : ℕ) (f : DyadicTorus k → ℝ) (y : DyadicTorus k) : ℝ :=
  (∑ j ∈ Finset.range n, (torusWalk^[j] f) y) / 12

theorem torusPotential_zero (f : DyadicTorus k → ℝ) : torusPotential 0 f = 0 := by
  funext y
  simp [torusPotential]

theorem torusPotential_succ (n : ℕ) (f : DyadicTorus k → ℝ) (y : DyadicTorus k) :
    torusPotential (n+1) f y = torusPotential n f y + (torusWalk^[n] f) y / 12 := by
  rw [torusPotential,Finset.sum_range_succ,add_div,torusPotential]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
