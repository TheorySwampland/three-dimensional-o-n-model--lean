module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Stack.Push

/-! A single shell satisfies the ordered budget at total cost one.
There are no comparisons between distinct layers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap

open QFTInfra.Foundation
open Collision.Ring (Stack)

variable {ν : State} {z : UnitFn} {y v : Point 2} {Δ u α M t : ℝ}

theorem Setting.valid (hS : Setting y v u α) (h : Regular ν z Δ)
    (_hM : 0 < M) (ht : 0 < t) (hsmall : M*t ≤ 1/8) :
    (Stack.empty.push (α*u) (patch Δ v u α) (-t)).Valid Δ 256 M 1 0 := by
  have hs : M * |-t| ≤ 1/8 := by rwa [abs_neg, abs_of_pos ht]
  have hp : Ring.Profile Δ 256 (α*u) (patch Δ v u α) :=
    Ring.shell_profile h.lower h.upper le_rfl v norm_one (mul_pos hS.radius hS.pos)
  refine ⟨Fin.cases hp (fun j => Fin.elim0 j), ?_, ?_,
    Fin.cases hs (fun j => Fin.elim0 j), ?_, le_rfl, by norm_num⟩
  · intro j k hjk
    exact (hjk (Subsingleton.elim (α := Fin 1) j k)).elim
  · intro j k hjk
    exact (hjk.ne (Subsingleton.elim (α := Fin 1) j k)).elim
  · refine (Stack.empty.push_total _ _ _ M).trans_le ?_
    rw [Stack.empty_total, add_zero]
    exact hs.trans (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap
