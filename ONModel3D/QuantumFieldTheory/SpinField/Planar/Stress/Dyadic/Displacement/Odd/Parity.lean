module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Definition

/-!
# Spatial and internal symmetries of the local tests
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Odd

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

/-- A signed coordinate involution and a set of internal symmetries.
The same cube and array arguments apply to a single coordinate
reflection and to central inversion. -/
structure Parity where
  flip : Fin 3 → Bool
  internal : Set (SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2)

namespace Parity

def point (P : Parity) (x : Site) : Site :=
  fun i => if P.flip i then -(x i) else x i

def full : Parity where
  flip _ := true
  internal := Set.univ

/-- Both independent sign changes of the real spin components. -/
def signs : Set (SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) :=
  {O | ∃ e : Fin 2 → Bool, ∀ v i, (O v) i = if e i then -(v i) else v i}

def axial (i : Fin 3) : Parity where
  flip j := decide (j = i)
  internal := signs

@[simp] theorem full_point : full.point = Neg.neg := by
  funext x i
  simp [point,full]

theorem axial_point (i : Fin 3) :
    (axial i).point = QFTInfra.LatticeMaximalCorrelation.axisReflection i 0 := by
  funext x j
  by_cases h : j = i
  · subst j
    simp [point, axial, QFTInfra.LatticeMaximalCorrelation.axisReflection]
  · simp [point, axial, QFTInfra.LatticeMaximalCorrelation.axisReflection, h]

theorem involutive (P : Parity) : Function.Involutive P.point := by
  intro x
  funext i
  simp only [point]
  split <;> simp

theorem add (P : Parity) (x y : Site) :
    P.point (x+y) = P.point x + P.point y := by
  funext i
  simp only [point,Pi.add_apply]
  split <;> omega

theorem smul (P : Parity) (n : ℕ) (x : Site) :
    P.point (n • x) = n • P.point x := by
  funext i
  simp only [point,Pi.smul_apply]
  split <;> simp

theorem mem (P : Parity) {u : Site} (hu : u ∈ box r) : P.point u ∈ box r := by
  rw [StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff]
  intro i
  have := coord_le hu i
  simp only [point]
  split <;> omega

theorem reindex (P : Parity) :
    P.point = QFTInfra.Lattice.MaximalCorrelation.signedPermutation
      (Equiv.refl _) (direction ∘ fun i => !(P.flip i)) := by
  funext u i
  cases h : P.flip i <;>
    simp [point, QFTInfra.Lattice.MaximalCorrelation.signedPermutation, direction, h]

end Parity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Odd
end
