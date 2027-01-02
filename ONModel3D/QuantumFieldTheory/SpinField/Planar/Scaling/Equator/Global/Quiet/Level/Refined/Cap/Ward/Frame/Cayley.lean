module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Map
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! In homogeneous coordinates the Cayley inversion simply exchanges
the second spatial coordinate and the radial coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame

open Critical Filter Set
open QFTInfra.Foundation (Point)
open Real
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ r t a : ℝ} {f g k : Test Q c} {x y : Point 2}

open Planar.Recovery.Plane (future)
open Cayley (point)

def cayley (z : Coord) : Coord :=
  ⟨(z.sq + 2*z.p 2 + z.unit)/2,(z.sq - 2*z.p 2 + z.unit)/2,
    ![z.p 0,z.p 1,(z.unit-z.sq)/2]⟩

theorem cayley_twice (z : Coord) : cayley (cayley z) = z := by
  refine Coord.ext ?_ ?_ ?_
  · change ((z.sq-2*z.p 2+z.unit)/2+2*((z.unit-z.sq)/2)+(z.sq+2*z.p 2+z.unit)/2)/2 = _
    ring
  · change ((z.sq-2*z.p 2+z.unit)/2-2*((z.unit-z.sq)/2)+(z.sq+2*z.p 2+z.unit)/2)/2 = _
    ring
  ext i
  fin_cases i <;> simp [cayley]
  ring

theorem cayley_at (hx : x ∈ future) (r : ℝ) :
    cayley (atScale x r) = atScale (point x) (r * Cayley.weight (point x)) := by
  have hk := Cayley.reciprocal hx
  have he : Cayley.weight (point x) = (Cayley.height x+2*x 2+1)/2 := by
    have ht := congrArg (Cayley.weight (point x) * ·) (Cayley.normalized hx)
    rw [← mul_assoc,hk] at ht
    linarith only [ht]
  refine Coord.ext ?_ ?_ ?_
  · simp only [cayley,atScale,Pi.smul_apply,smul_eq_mul,he]
    ring
  · simp only [cayley,atScale,Pi.smul_apply,smul_eq_mul,Cayley.image hx]
    linear_combination (2*r*x 2) * hk - r * he
  ext i
  fin_cases i
  · change r*x 0 = r*Cayley.weight (point x) * point x 0
    rw [Cayley.zero,← mul_assoc, mul_assoc r (Cayley.weight _),hk,mul_one]
  · change r*x 1 = r*Cayley.weight (point x) * point x 1
    rw [Cayley.one,← mul_assoc, mul_assoc r (Cayley.weight _),hk,mul_one]
  change (r-r*Cayley.height x)/2 = r*Cayley.weight (point x) * point x 2
  have ht := congrArg (Cayley.weight (point x) * ·) (Cayley.axis hx)
  rw [← mul_assoc _ (Cayley.weight x),hk] at ht
  linear_combination (-r/2) * ht

theorem forward (d : Scalar.Law Q c Δ) (f : Test Q c) :
    Push Δ f (Cayley.transform d f) cayley := by
  refine changes fun x hx => ?_
  have hu : x ∈ future := f.upper x (subset_closure hx)
  refine ⟨_,_,Cayley.pos (Cayley.upper hu),cayley_at hu,?_⟩
  rw [Cayley.apply,Cayley.twice hu]

theorem transformed (d : Scalar.Law Q c Δ) (f : Test Q c) :
    Maps Δ f (Cayley.transform d f) cayley := by
  have h := forward d (Cayley.transform d f)
  rw [Cayley.involution] at h
  exact maps_of_inverse (forward d f) h cayley_twice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end
