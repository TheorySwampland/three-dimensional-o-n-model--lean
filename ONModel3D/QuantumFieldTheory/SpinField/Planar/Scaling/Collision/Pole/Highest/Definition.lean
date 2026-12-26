module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Polar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Divisibility
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Degree

/-! The negative labels have two possible locations: the highest-charge
point at distance R, and a single local insertion. Positive labels are
assigned independently of the negative location map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter QFTInfra.Foundation
open Collision.Ring (factor)
open scoped Topology

def outside := (𝓝[≠] (0 : Point 2)).curry (atTop : Filter ℝ)
def inward := 𝓝[{v : Point 2 | 0 < v 0}] (0 : Point 2)
def cone := inward.curry (atTop : Filter ℝ)

def ends (b : Bool) : Point 2 := if b then 0 else tip

variable {I : Type} [DecidableEq I]

def ranked (ν : State) (z : UnitFn) (Δ R t : ℝ) (x : I → Point 2) (p : I) (v : Point 2) :
    Stable.Data I :=
  Stable.scaled (fun P N => (Cloud.joint ν z (P.map x)
    (N.map fun j => if j = p then remote R else v) : ℂ))
    (fun _ => 1) (fun j => if j = p then (factor Δ R)⁻¹ else t)

def high (ν : State) (z : UnitFn) (Δ : ℝ) (a : Point 2 × ℝ) :=
  ranked ν z Δ a.2 (powerKernel Δ 0 a.1)⁻¹ ends true a.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
end
