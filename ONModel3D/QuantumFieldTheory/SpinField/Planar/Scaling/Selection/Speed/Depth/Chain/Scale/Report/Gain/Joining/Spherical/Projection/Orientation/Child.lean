module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Offset
import Mathlib.Tactic.Linarith

/-! The local digit changes only in the reflected coordinate. In
particular taking the parent commutes with reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Atlas
open QFTInfra.Foundation (Point)

namespace Orientation

variable {n b m : ℕ} {μ c : ℝ}


theorem reverse_tick (x : Fin (2*n)) (i : Fin b) :
    (subdivide n b (x,i)).rev = subdivide n b (x.rev,i.rev) := by
  apply Fin.ext
  have h : x.rev.val + x.val + 1 = 2*n := by rw [Fin.val_rev]; omega
  have hr : i.rev.val + i.val + 1 = b := by rw [Fin.val_rev]; omega
  have h₁ := congrArg (fun y => b*y) h
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at h₁
  rw [Nat.mul_comm b (2*n),Nat.mul_assoc] at h₁
  rw [Fin.val_rev,subdivide_val,subdivide_val]
  omega

def digit (y : Cell n) (i : Cell.Digit b) : Cell.Digit b :=
  fun j => if y.1.succAbove j = 0 then (i j).rev else i j

theorem mirror_child (y : Cell n) (i : Cell.Digit b) :
    (y.child i).mirror = y.mirror.child (digit y i) := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
  by_cases h : y.1.succAbove j = 0 <;> simp [Cell.child,Cell.mirror,digit,h,reverse_tick]

theorem parent_mirror (hb : 0 < b) (x : Cell (n*b)) :
    Cell.parent hb x.mirror = (Cell.parent hb x).mirror := by
  obtain ⟨⟨y,i⟩,rfl⟩ := (Cell.split n b).surjective x
  change Cell.parent hb (y.child i).mirror = (Cell.parent hb (y.child i)).mirror
  rw [mirror_child,Cell.parent_child,Cell.parent_child]

end Orientation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
