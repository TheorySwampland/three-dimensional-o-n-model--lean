module

public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Momentum
public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Projector
public import ONModel3D.StatisticalMechanics.Cylinder.Spectral.Definition
import Mathlib.Tactic

/-! The Fourier projector on each transfer level is exactly the projector
to the prescribed layer momentum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy

open Spectral (level)

variable {N L : ℕ+} {β b E : ℝ} {p : Option Momentum}

def pull (N L : ℕ+) (β b E : ℝ) (y : Square L) : Module.End ℂ (level N L β b E) :=
  Spectral.block (translate N y) (translate_preserving N y) (kernel_translate β y) b E

theorem pull_apply (y : Square L) (v : level N L β b E) (s : Layer N L) :
    (pull N L β b E y v).val s = v.val (translate N y s) := rfl

theorem pull_zero (v : level N L β b E) : pull N L β b E 0 v = v := by
  refine Subtype.ext <| ContinuousMap.ext fun s => ?_
  rw [pull_apply,translate_zero]

theorem pull_add (y z : Square L) (v : level N L β b E) :
    pull N L β b E y (pull N L β b E z v) = pull N L β b E (y + z) v := by
  refine Subtype.ext <| ContinuousMap.ext fun s => ?_
  rw [pull_apply,pull_apply,pull_apply,add_comm y,translate_add]

def block (N L : ℕ+) (β b E : ℝ) (p : Option Momentum) :
    Submodule ℂ (level N L β b E) where
  carrier := {v | HasMomentum p v.val}
  zero_mem' := by intro k _ i s; simp
  add_mem' := by
    intro v w hv hw k hk i s
    change v.val _ + w.val _ = _ * (v.val s + w.val s)
    rw [hv k hk i s,hw k hk i s,mul_add]
  smul_mem' := by
    intro a v hv k hk i s
    change a * v.val _ = _ * (a * v.val s)
    rw [hv k hk i s,mul_left_comm]

theorem mem_block {v : level N L β b E} :
    v ∈ block N L β b E p ↔ HasMomentum p v.val := Iff.rfl

theorem block_none (N L : ℕ+) (β b E : ℝ) : block N L β b E none = ⊤ := by
  exact top_unique fun _ _ _ h => nomatch h

theorem block_iff (k : Momentum) (v : level N L β b E) :
    v ∈ block N L β b E (some k) ↔
      ∀ y, pull N L β b E y v = phase (reduce L k) y • v := by
  rw [mem_block,momentum_iff]
  exact ⟨fun h y => Subtype.ext (h y),fun h y => congrArg Subtype.val (h y)⟩

theorem block_proj (N L : ℕ+) (β b E : ℝ) (k : Momentum) :
    LinearMap.IsProj (block N L β b E (some k)) (pick (pull N L β b E) (reduce L k)) :=
  projection _ _ pull_add (block_iff k)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy
end
