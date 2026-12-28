module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Result.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Formula.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Geometry

/-! Only balanced terms contribute to the distant packet. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg

open Collision QFTInfra.Foundation
open FirstZero.Return (Tail)
open Pole (tip remote remote_ne_tip sum sum_const_mul sum_normalize)
open List (replicate)

variable {ν : Path} {z : UnitFn}

theorem far_packet_at (U : Tail) (h : SeparatedBound ν z U) (Γ : Ring.Gauge)
    (k : ℕ) (v : Point 2) {R : ℝ} (hR : 0 < R) :
    packetAt U ν z Γ (R/2) (replicate k tip) (replicate (k+1) (remote R)) v =
      Pole.normalRatio Γ R k * sum 0 (fun j => farAt U ν z Γ j v R) (fun j => pureAt U ν z Γ j R) k := by
  have hu (i j : ℕ) (hij : i ≠ j) :
      joint U ν z (replicate i tip) (replicate j (remote R)) = 0 := by
    refine joint_unbalanced_sep U h ?_ (by simpa only [List.length_replicate] using hij)
    intro x hx hy
    exact remote_ne_tip R ((List.eq_of_mem_replicate hy).symm.trans (List.eq_of_mem_replicate hx))
  let a (j : ℕ) := joint U ν z ([0,0] ++ replicate j tip) ([v] ++ replicate (j+1) (remote R))
  let b (j : ℕ) := joint U ν z (replicate j tip) (replicate j (remote R))
  rw [packetAt, responseAt, Collision.Odd.blend_replicate,
    Collision.Odd.repeated_active_of_replicate _ _ _ _ _ hu, Collision.Odd.normalAt, List.length_replicate,
    Pole.sum_normalize_at Γ hR a b k, mul_div_assoc]
  refine congrArg (Pole.normalRatio Γ R k * ·) ?_
  rw [div_eq_mul_inv, mul_comm, ← sum_const_mul]
  refine congrArg (fun c => sum 0 c (fun j => pureAt U ν z Γ j R) k) (funext fun j => ?_)
  simp only [a, farAt, div_eq_mul_inv, mul_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg
