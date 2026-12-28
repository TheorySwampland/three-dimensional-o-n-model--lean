module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Pin

/-! # Conditional pin densities on the coarse lattice -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

/-- The center and the inner cube of a coarse site. -/
def center (s : ℕ) (i : Site) : Site := (64 * s) • i

def block (s : ℕ) (i : Site) : Finset Site := move (center s i) (box s)

def outer (s : ℕ) (c : Site) : Finset Site := move c (box (5 * s))

def wall (s : ℕ) (c : Site) : Finset Site := move c (cubeWall (5 * s))

namespace Field

/-- Fix the core to angle `t` and the wall to the observed configuration. -/
def applyPins (D S T : Finset Site) (t : Circle) (σ : SpinConfiguration 2) (η : Pattern 2 D) :
    Pattern 2 D :=
  fun i => if i.val ∈ S then XY.point.symm t else if i.val ∈ T then σ i.val else η i

def mass (D S T : Finset Site) (t : Circle) (σ : SpinConfiguration 2) : ℝ :=
  ∫ η, ONModel3D.weight betaChi D 0 (applyPins D S T t σ η) ∂reference 2 D

def raw (s : ℕ) (c : Site) (S : Finset Site) (t : Circle) (σ : SpinConfiguration 2) : ℝ :=
  mass (outer s c) S (wall s c) t σ / mass (outer s c) ∅ (wall s c) t σ

def W (D : Finset Site) := graphWeight (Angle.start D) (Angle.stop D) (fun _ => betaChi)

def p (D S : Finset Site) : ℝ := marginal (region D S) (W D) 1

end Field

/-- Normalize the conditional density by its value averaged over the free law. -/
def pin (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (c : Site) (S : Finset Site)
    (t : Circle) (σ : SpinConfiguration 2) : ℝ :=
  Field.raw s c S t σ / ∫ ω, Field.raw s c S t ω ∂ν.toMeasure

def H (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (i : Site) : SpinConfiguration 2 → ℝ :=
  pin ν s (center s i) (block s i) 1

def Hπ (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (i : Site) : SpinConfiguration 2 → ℝ :=
  pin ν s (center s i) (block s i) (-1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
