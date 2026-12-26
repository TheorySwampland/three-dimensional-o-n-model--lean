module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Stack.Push

/-! A single shell satisfies the ordered budget at total cost one.
There are no comparisons between distinct layers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap

open QFTInfra.Foundation
open Collision.Ring (Stack)

variable {ν : State} {z : UnitFn} {y v : Point 2} {Γ : Ring.Gauge} {Δ u α C M t : ℝ}

private theorem valid_of_profile {D : Ring.Zone} {r : ℝ} (hp : Ring.ProfileAt Γ C r D)
    (ht : 0 < t) (hsmall : M*t ≤ 1/8) :
    (Stack.empty.push r D (-t)).ValidAt Γ C M 1 0 := by
  have hs : M * |-t| ≤ 1/8 := by rwa [abs_neg, abs_of_pos ht]
  refine ⟨Fin.cases hp (fun j => Fin.elim0 j), ?_, ?_,
    Fin.cases hs (fun j => Fin.elim0 j), ?_, le_rfl, by norm_num⟩
  · intro j k hjk
    exact (hjk (Subsingleton.elim (α := Fin 1) j k)).elim
  · intro j k hjk
    exact (hjk.ne (Subsingleton.elim (α := Fin 1) j k)).elim
  · refine (Stack.empty.push_total _ _ _ M).trans_le ?_
    rw [Stack.empty_total, add_zero]
    exact hs.trans (by norm_num)

theorem Setting.valid_at (hS : Setting y v u α) (h : Ring.Control ν z Γ)
    (hC : 256 ≤ C) (hr : Γ.Comparable (α*u) C)
    (_hM : 0 < M) (ht : 0 < t) (hsmall : M*t ≤ 1/8) :
    (Stack.empty.push (α*u) (patchAt Γ v u α) (-t)).ValidAt Γ C M 1 0 :=
  valid_of_profile (Ring.shell_profile_at h hC v norm_one hS.mul_pos hr) ht hsmall

theorem Setting.valid (hS : Setting y v u α) (h : Regular ν z Δ)
    (_hM : 0 < M) (ht : 0 < t) (hsmall : M*t ≤ 1/8) :
    (Stack.empty.push (α*u) (patch Δ v u α) (-t)).Valid Δ 256 M 1 0 :=
  (valid_of_profile (Ring.shell_profile h.lower h.upper le_rfl v norm_one hS.mul_pos).general
    ht hsmall).original

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap
