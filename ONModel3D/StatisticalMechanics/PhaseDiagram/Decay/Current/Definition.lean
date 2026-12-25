module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutWard

/-! The correlation of the normal angular current and the slab of the Ward
identity in ward/peak.md, for one internal plane and any number of components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Cut (cross current)

variable {N : ℕ+}

/-- Minus the correlation of the angular currents of two bonds along the first
axis at distance `R`, without the inverse temperature. -/
def flow (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) : ℝ :=
  -∫ σ, current i j 0 (axis 1) σ * current i j (axis R) (axis (R+1)) σ ∂ν.toMeasure

/-- The sites of height at most `3 * T` over the square of half-width `D`. -/
def slab (T D : ℕ) : Finset Site :=
  Fintype.piFinset fun k => if k = 0 then Finset.Icc (-(3*T : ℤ)) (3*T) else Finset.Icc (-(D : ℤ)) D

/-- The second source, at distance `4 * D` from `axis k` along the second axis. -/
def far (D k : ℕ) : Site := axis k + Pi.single 1 (4*D : ℤ)

/-- The current of the bond `e` against the pair of sources at height `k`. -/
def reading (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (D : ℕ)
    (e : LatticeBond) (k : ℕ) : ℝ :=
  ∫ σ, cross i j (axis k) (far D k) σ * current i j e.1 (target e) σ ∂ν.toMeasure

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current
end
