module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Reflection
import Mathlib.Tactic.Ring

/-! Move the modular quarter power into the Gaussian parameter.
The two opposite real subspaces produce shifts of opposite signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear

open Filter MeasureTheory Set
open Complex (I)
open Real (exp)
open scoped Topology Real ComplexConjugate

variable {n : ℕ} {z w : ℂ} {s t L : ℝ}
open UniqueCFT.Modular
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StandardSubspace H} {x y v : H}

open Refined.Quarter (along)

theorem inner_shift (hx : x ∈ S.toClosedSubmodule) (hn : 0 < n) (z : ℂ) :
    whole S n z (along S x (π/2)) = whole S n (z+height) x := by
  have he : -conj (z+height) = -conj z+height := by
    rw [height,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  rw [reflected,reflected,he,orbit_shift hx hn]

theorem outer_shift (hy : y ∈ S.symplComp.toClosedSubmodule) (hn : 0 < n) (z : ℂ) :
    whole S n z (along S.symplComp y (π/2)) = whole S n (z-height) y := by
  have he : conj (z-height) = conj z+height := by
    rw [height,map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  rw [complementary,complementary,he,orbit_shift hy hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end
