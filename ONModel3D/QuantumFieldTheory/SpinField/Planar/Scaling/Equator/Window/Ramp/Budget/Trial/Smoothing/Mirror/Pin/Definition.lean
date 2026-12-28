module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal.Pin

/-! Sign sums at two endpoints. All factors belonging only
to opened or closed bonds within an endpoint are kept outside. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Affinity

variable {V E : Type}

def axial (z : Circle) (r : Bool) : Circle :=
  let w := if 0 ≤ XY.re z then z else -z
  if r then w else -w

def angle (a : V → Circle) (f g : V → V) (u v : V → Bool) : V → Circle :=
  orient g (fun i => axial (a i) (u (f i))) v

variable [Fintype V] [DecidableEq V] [Fintype E]

def mass (S : Finset V) (x y : E → V) (J : E → ℝ) (a : V → Circle) (f g : V → V) : ℝ :=
  ∑ u, ∑ v, pinned S (graphWeight x y (outside S x y J)) (angle a f g u v)

def total (S T : Finset V) (x y : E → V) (J : E → ℝ)
    (a b : V → Circle) (f g h k : V → V) : ℝ :=
  ∑ u, ∑ v, ∑ w, ∑ z, joint S T (graphWeight x y (outside (S ∪ T) x y J))
    (angle a f g u v) (angle b h k w z)

def word (S T : Finset V) (x y : E → V) (J : E → ℝ)
    (a b : V → Circle) (f g h k : V → V) (i j i' j' : V) : ℝ :=
  ∑ u, ∑ v, ∑ w, ∑ z, sign (u i) * sign (v j) * sign (w i') * sign (z j') *
    joint S T (graphWeight x y (outside (S ∪ T) x y J)) (angle a f g u v) (angle b h k w z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin
end
