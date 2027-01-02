module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Cell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Orthogonality to the unit sphere expresses each reflection as a
single increment in homogeneous coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame

open Critical Filter Set
open QFTInfra.Foundation (Point)
open Real
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ r t a : ℝ} {f g k : Test Q c} {x y : Point 2}
open QFTInfra.CFT (axis)
variable {i : Fin 3} {u : Point 2}
variable {σ R b : ℝ}
open Pose (near)
open Planar.Recovery.Plane.Footprint (planeLift)
variable {w z : ℂ}

def amount (i : Fin 3) (a : ℝ) (z : Coord) :=
  (z.sq+z.unit-2*a*z.p i)/(a^2-1)

def reflectAt (i : Fin 3) (a : ℝ) (z : Coord) : Coord :=
  ⟨z.unit+amount i a z,z.sq+amount i a z,z.p+(a*amount i a z) • axis i⟩

theorem reflected (hr : 0 < r) (he : r^2 = a^2-1) (i : Fin 3) (z : Coord) :
    place i a r (invert (localize i a r z)) = reflectAt i a z := by
  let y := move i (-a) z
  have h₁ : r⁻¹*(r⁻¹*y.sq) = z.unit+amount i a z := by
    dsimp only [y,move,amount]
    rw [← he]
    field_simp
    linear_combination -z.unit * he
  have h₂ : y.p i = z.p i - a*z.unit := by
    simp [y,move,component,sub_eq_add_neg]
  refine Coord.ext h₁ ?_ ?_
  · change (r⁻¹)⁻¹*(r*z.unit)+2*a*y.p i+a^2*(r⁻¹*(r⁻¹*y.sq)) = z.sq+amount i a z
    rw [h₁,h₂,inv_inv,← mul_assoc,← sq,he]
    have hv : (a^2-1)*amount i a z = z.sq+z.unit-2*a*z.p i :=
      mul_div_cancel₀ _ (he ▸ (sq_pos_of_pos hr).ne')
    linarith only [hv]
  change z.p+(-a*z.unit) • axis i+(a*(r⁻¹*(r⁻¹*y.sq))) • axis i =
    z.p+(a*amount i a z) • axis i
  rw [h₁,add_assoc,← add_smul]
  congr 2
  ring

theorem marked (d : Scalar.Law Q c Δ) (hi : i ≠ 0) (hr : 0 < r) (he : r^2 = a^2-1)
    (f : Test Q c) :
    Maps Δ f (f.circle d (mark i a) hr) (reflectAt i a) :=
  (mark_circle d hi a hr f).replace (reflected hr he i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end
