module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Definition

/-! A real observation of two sign tables, forgetting their common
sign. The price uses the uniform average of its absolute value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored

variable {V E : Type}

abbrev Test (V : Type) := (V → Bool) → (V → Bool) → ℝ

def Reads (K L : Finset V) (F : Test V) : Prop :=
  ∀ u v u' v', (∀ i ∈ K, u i = u' i) → (∀ i ∈ L, v i = v' i) → F u v = F u' v'

def Symmetric (F : Test V) : Prop :=
  ∀ u v, F (fun i => !(u i)) (fun i => !(v i)) = F u v

variable [Fintype V] [DecidableEq V] [Fintype E]

def mean (F : Test V) : ℝ :=
  (∑ u, ∑ v, |F u v|) / (Fintype.card (V → Bool) : ℝ)^2

def single (S : Finset V) (x y : E → V) (J : E → ℝ) (a : V → Circle)
    (f g : V → V) (F : Test V) : ℝ :=
  ∑ u, ∑ v, F u v * pinned S (graphWeight x y (outside S x y J)) (Pin.angle a f g u v)

def pair (S T : Finset V) (x y : E → V) (J : E → ℝ)
    (a b : V → Circle) (f g h k : V → V) (F G : Test V) : ℝ :=
  ∑ u, ∑ v, ∑ w, ∑ z, F u v * G w z *
    joint S T (graphWeight x y (outside (S ∪ T) x y J))
      (Pin.angle a f g u v) (Pin.angle b h k w z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern
end
