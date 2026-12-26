module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Formula.Sum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Geometry

/-! On the unmarked copy the clusters remain disjoint for every
positive exterior radius. Charge balance on that copy gives the
triangular expansion at the chosen dyadic tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Collision QFTInfra.Foundation
open Return (Tail)
open Pole (tip remote remote_ne_tip sum sum_const_mul sum_normalize)
open List (replicate)

variable {ν : State} {z : UnitFn} {Δ : ℝ}

theorem far_packet (U : Tail) (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (k : ℕ) (v : Point 2) {R : ℝ} (hR : 0 < R) :
    packet U ν z Δ (R/2) (replicate k tip) (replicate (k+1) (remote R)) v =
      sum Δ (fun j => far U ν z Δ j v R) (fun j => Leg.pure U ν z Δ j R) k := by
  have hu (i j : ℕ) (hij : i ≠ j) :
      joint U ν z (replicate i tip) (replicate j (remote R)) = 0 := by
    refine joint_unbalanced U h hg ?_ (by simpa only [List.length_replicate] using hij)
    intro x hx hy
    exact remote_ne_tip R ((List.eq_of_mem_replicate hy).symm.trans (List.eq_of_mem_replicate hx))
  let a (j : ℕ) := joint U ν z ([0,0] ++ replicate j tip) ([v] ++ replicate (j+1) (remote R))
  let b (j : ℕ) := joint U ν z (replicate j tip) (replicate j (remote R))
  rw [packet, response, Odd.blend_replicate,
    Odd.repeated_active_of_replicate _ _ _ _ _ hu, Odd.normal, List.length_replicate,
    sum_normalize Δ hR a b k, div_eq_mul_inv, mul_comm, ← sum_const_mul]
  refine congrArg (fun c => sum Δ c (fun j => Leg.pure U ν z Δ j R) k) (funext fun j => ?_)
  simp only [a, far, div_eq_mul_inv, mul_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
