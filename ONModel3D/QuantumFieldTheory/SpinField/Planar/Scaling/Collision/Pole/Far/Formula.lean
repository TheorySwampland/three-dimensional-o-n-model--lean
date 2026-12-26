module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Formula.Sum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Result.Basic

/-! Only the unmarked copy needs charge balance. Its two pure clusters
are disjoint regardless of the marked inner site. Carry the inverse
inner covariance through the sum without cancelling it. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open QFTInfra.Foundation
open Cloud (joint joint_unbalanced)
open List (replicate)

variable {ν : State} {z : UnitFn} {Δ : ℝ}

theorem far_packet (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (k : ℕ) (v : Point 2) {R : ℝ} (hR : 0 < R) :
    packet ν z Δ (R/2) (replicate k tip) (replicate (k+1) (remote R)) v =
      sum Δ (fun j => far ν z Δ j v R) (fun j => Pole.pure ν z Δ j R) k := by
  have hu (i j : ℕ) (hij : i ≠ j) :
      joint ν z (replicate i tip) (replicate j (remote R)) = 0 := by
    refine joint_unbalanced h hg ?_ (by simpa only [List.length_replicate] using hij)
    intro x hx hy
    exact remote_ne_tip R ((List.eq_of_mem_replicate hy).symm.trans (List.eq_of_mem_replicate hx))
  let a (j : ℕ) := joint ν z ([0,0] ++ replicate j tip) ([v] ++ replicate (j+1) (remote R))
  let b (j : ℕ) := joint ν z (replicate j tip) (replicate j (remote R))
  rw [packet, Odd.response, Odd.blend_replicate,
    Odd.repeated_active_of_replicate _ _ _ _ _ hu, Odd.normal, List.length_replicate,
    sum_normalize Δ hR a b k, div_eq_mul_inv, mul_comm, ← sum_const_mul]
  refine congrArg (fun c => sum Δ c (fun j => Pole.pure ν z Δ j R) k) (funext fun j => ?_)
  simp only [a, far, div_eq_mul_inv, mul_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
