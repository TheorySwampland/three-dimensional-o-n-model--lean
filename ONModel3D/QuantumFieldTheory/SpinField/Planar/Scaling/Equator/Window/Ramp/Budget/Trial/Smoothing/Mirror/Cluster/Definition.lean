module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster.Representative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Likelihood

/-! # Two-color magnetic records and their private sign average -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster

open NonGaussian Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open LayerBridge.Twist (graphWeight)
open WallGate
open Classical

variable {A U B Ω : Finset Site} {ω : BondState A} {i : Fin 2} {x y : Site}

variable (o : ↥Ω) {F G : (↥Ω → Circle) → ℝ}

def inner (ω : BondState A) (a : ↥Ω → Circle) :=
  sample Ω (kernel ω) a * graphWeight (first o) (last o)
    (Uncolored.inside (region Ω A) (first o) (last o) (XY.freeCoupling betaChi Ω Ω)) a

def rotate (U : Finset Site) (ω : BondState A) (a : ↥Ω → Circle) (u v : ↥Ω → Bool) :=
  Pin.angle a (q o U ω 0) (q o U ω 1) u v

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Average every sign whose component misses the outer wall.
The remaining dependence is confined to the active components. -/
def hide (S T : Finset V) (L : Pattern.Test V) : Pattern.Test V :=
  fun u v => (∑ s, ∑ t, L (Uncolored.merge S u s) (Uncolored.merge T v t)) /
    (Fintype.card (V → Bool) : ℝ)^2

def read (U B : Finset Site) (ω : BondState A) (F : (↥Ω → Circle) → ℝ)
    (a : ↥Ω → Circle) : Pattern.Test ↥Ω :=
  hide (labels o U ω 0 B) (labels o U ω 1 B) (fun u v => F (rotate o U ω a u v))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster
end
