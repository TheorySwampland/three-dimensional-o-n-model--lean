module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Turn

/-! A quarter turn permutes the six unoriented diagonals. It reverses
all weights of the mode in that coordinate plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

def quarter (k : Fin 3) := plane (axes k).1 (axes k).2 (Real.pi/2)

def swapAxis (k : Fin 3) := Equiv.swap (axes k).1 (axes k).2

def nextSign (k a : Fin 3) (s : Bool) : Bool :=
  if a = (axes k).1 then s else !s

theorem nextSign_twice (k a : Fin 3) (s : Bool) : nextSign k a (nextSign k a s) = s := by
  by_cases h : a = (axes k).1 <;> simp [h, nextSign]

def faceOrder (k : Fin 3) : Equiv.Perm Index where
  toFun d := (swapAxis k d.1, nextSign k d.1 d.2.1, d.2.2)
  invFun d := (swapAxis k d.1, nextSign k (swapAxis k d.1) d.2.1, d.2.2)
  left_inv d := by simp [swapAxis, nextSign_twice]
  right_inv d := by simp [swapAxis, nextSign_twice]

theorem quarter_radius (k : Fin 3) (z : Point 2) : radius (quarter k z) = radius z := by
  rw [quarter, ← plane_mulVec, Geometry.radius_mulVec (plane_orthogonal (mode_swap k) _)]

theorem Shell.quarter (hz : Shell z) (k : Fin 3) : Shell (Contact.quarter k z) := by
  simpa only [Shell, quarter_radius] using hz

theorem faceOrder_color (k : Fin 3) (d : Index) : color (faceOrder k d) = color d := rfl

theorem faceOrder_weight (a : Mode) (d : Index) :
    coefficient Δ B q (mode a) (faceOrder a.1 d) = -coefficient Δ B q (mode a) d := by
  rcases a with ⟨j,b⟩
  rcases d with ⟨k,s,c⟩
  simp only [coefficient, weight_mode, faceOrder, Equiv.coe_fn_mk]
  fin_cases j <;> fin_cases k <;> cases b <;> cases s <;>
    norm_num [direction, axes, swapAxis, nextSign, Equiv.swap_apply_def]

private theorem quarter_coord (k : Fin 3) (z : Point 2) (a : Fin 3) :
    quarter k z a = if a = (axes k).1 then z (axes k).2
      else if a = (axes k).2 then -z (axes k).1 else z a := by
  unfold quarter
  by_cases h : a = (axes k).1
  · subst a
    simp [plane_left (mode_swap k)]
  by_cases h' : a = (axes k).2
  · subst a
    simp [h, plane_right (mode_swap k)]
  simp [h, h', plane_other h h']

theorem faceOrder_dir (k : Fin 3) (d : Index) :
    quarter k (dir d) = dir (faceOrder k d) ∨
    quarter k (dir d) = -dir (faceOrder k d) := by
  rcases d with ⟨a,s,c⟩
  change quarter k (faceDirection a s) = faceDirection (swapAxis k a) (nextSign k a s) ∨
    quarter k (faceDirection a s) = -faceDirection (swapAxis k a) (nextSign k a s)
  fin_cases k <;> fin_cases a <;> cases s <;>
    (first
      | left; funext i; fin_cases i <;>
        norm_num [quarter_coord, faceDirection, axes, axis, direction, Pi.single_apply,
          swapAxis, nextSign, Equiv.swap_apply_def]; done
      | right; funext i; fin_cases i <;>
        norm_num [quarter_coord, faceDirection, axes, axis, direction, Pi.single_apply,
          swapAxis, nextSign, Equiv.swap_apply_def])

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
