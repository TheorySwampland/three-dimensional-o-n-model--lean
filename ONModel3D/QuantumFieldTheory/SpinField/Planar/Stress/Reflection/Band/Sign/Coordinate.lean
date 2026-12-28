module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Lattice
public import Mathlib.Tactic.FinCases

/-! # Either color as the increasing amplitude coordinate -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign

open Critical.AxialComparison Construction Construction.WallGate
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory NonGaussian
open scoped Topology unitInterval

variable {Ω S T : Finset Site} {i j : Fin 2}

def coordinate (i : Fin 2) (u : Pattern 2 Ω) : ↥Ω → I :=
  if i = 0 then squaredField u else otherBlock (squaredField u)

theorem coordinate_preserving (Ω : Finset Site) (i : Fin 2) :
    MeasurePreserving (coordinate i) (reference 2 Ω) (Measure.pi fun _ => amplitudePrior) := by
  fin_cases i
  · exact squaredField_preserving _
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.swap (1 : Fin (2 : ℕ+)) 0)
  have he : coordinate (Ω := Ω) 1 = squaredField ∘ rotatePattern U Ω := by
    funext u x
    apply Subtype.ext
    change (unitInterval.symm (squaredAmplitude (u x))).val =
      (u x).val (Equiv.swap (1 : Fin (2 : ℕ+)) 0 0) ^ 2
    rw [Equiv.swap_apply_right, unitInterval.coe_symm_eq]
    change 1 - (u x).val 0 ^ 2 = _
    linarith only [planar_squares (u x)]
  change MeasurePreserving (coordinate (Ω := Ω) 1) _ _
  rw [he]
  exact (squaredField_preserving _).comp (rotatePattern_measurePreserving U Ω)

theorem coordinate_other (hij : i ≠ j) (u : Pattern 2 Ω) :
    coordinate j u = otherBlock (coordinate i u) := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · rfl
  · funext x
    exact (unitInterval.symm_symm _).symm
  · exact (hij rfl).elim

theorem amplitude_eq (S T : Finset Site) (i : Fin 2) (u : Pattern 2 Ω) :
    Model.amplitude S T i u = raised (region Ω S ∪ region Ω T) (coordinate i u) := by
  funext x
  by_cases he : i = 0 <;>
    simp [Model.amplitude, coordinate, raised, he, squaredField, otherBlock]

variable (M : Model Ω S T) (p : ↥Ω → ℝ)

theorem partition_density (hij : i ≠ j) (u : Pattern 2 Ω) :
    M.partition p u =
      density (region Ω S ∪ region Ω T) (M.start i) (M.stop i) (M.start j) (M.stop j)
        (M.coupling p i) (M.coupling p j) (coordinate i u) := by
  rw [density, ← coordinate_other hij, ← amplitude_eq, ← amplitude_eq, Model.partition,
    Fin.prod_univ_two]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · rfl
  · exact mul_comm _ _
  · exact (hij rfl).elim

theorem integral_mean (i : Fin 2) {F : (↥Ω → I) → ℝ} (h : Continuous F) :
    (∫ u, F (coordinate i u) ∂reference 2 Ω) = mean F := by
  have hm := coordinate_preserving Ω i
  rw [← integral_map hm.aemeasurable h.aestronglyMeasurable, hm.map_eq]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign
end
