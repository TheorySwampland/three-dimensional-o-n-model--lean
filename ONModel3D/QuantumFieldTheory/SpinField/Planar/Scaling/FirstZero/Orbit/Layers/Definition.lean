module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Fan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Selected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Edge

/-! The same family of short legs is used in every reflected square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers

open Collision Filter
open Collision.Lower (direct mix)
open Descent (entry)
open scoped Topology

def Lowers (q : Cycle) (ν : State) (z : UnitFn) (Δ c : ℝ) (i : ℕ) (m : ℝ) : Prop :=
  Tendsto (fun p =>
    let F := direct ν z c p.2 (mix Δ p.1 p.2)
    entry F i 1 i 1 - 2*m*entry F i 0 (i-1) 1 + m^2*entry F (i-1) 0 (i-1) 0)
    q.spread (𝓝 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
end
