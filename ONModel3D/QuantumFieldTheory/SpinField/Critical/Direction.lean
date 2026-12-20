module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Layer

/-! Coordinate and face-diagonal normal directions in the Hankel
representation. In the diagonal case, only the even sublattice occurs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation
  (IsReflectionPositiveState axisReflection diagonalReflection)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {I : Type} [Fintype I]

theorem axis_hankel (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (i : Fin 3) (u : I → Site) (hu : ∀ s, u s i = 0) (c : I → ℝ) :
    HankelPositive (layerCorrelation ν (Pi.single i 1) u c) := by
  apply hankel_of_layers hs hr.stationary
  intro n
  refine ⟨_,_,hr.axis i (-(n:ℤ)),?_,?_⟩
  · intro s d
    change -(n:ℤ) ≤ 2 * (d • (Pi.single i 1 : Site) + u s) i
    simp [hu]
    omega
  · intro s d
    funext l
    by_cases hl : l = i <;> simp [axisReflection,hl,hu]
    omega

def diagonalStep (i j : Fin 3) (ε : ℤ) : Site :=
  Pi.single i 1 + Pi.single j ε

theorem diagonal_hankel (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (i j : Fin 3) (hij : i ≠ j) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (u : I → Site) (hu : ∀ s, u s i + ε * u s j = 0) (c : I → ℝ) :
    HankelPositive (layerCorrelation ν (diagonalStep i j ε) u c) := by
  apply hankel_of_layers hs hr.stationary
  intro n
  refine ⟨_,_,hr.diagonal i j hij ε hε (-(n:ℤ)),?_,?_⟩
  · intro s d
    change -(n:ℤ) ≤ (d • diagonalStep i j ε + u s) i +
      ε * (d • diagonalStep i j ε + u s) j
    have h := hu s
    rcases hε with rfl | rfl <;> simp [diagonalStep,hij,hij.symm] at h ⊢ <;> omega
  · intro s d
    have h := hu s
    funext l
    by_cases hl : l = i
    · subst l
      rcases hε with rfl | rfl <;>
        simp [diagonalReflection,diagonalStep,hij,hij.symm] at h ⊢ <;> omega
    by_cases hl' : l = j
    · subst l
      rcases hε with rfl | rfl <;>
        simp [diagonalReflection,diagonalStep,hij,hij.symm] at h ⊢ <;> omega
    · simp [diagonalReflection,diagonalStep,hl,hl']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
