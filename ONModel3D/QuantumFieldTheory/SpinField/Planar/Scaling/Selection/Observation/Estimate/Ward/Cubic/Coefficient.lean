module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic.Translate

/-! # Adjacent cubic interpolants in a common physical frame -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Discrete (diff)
open Detector (point)
open QFTInfra.Foundation
open scoped ContDiff Topology

open Construction.Displacement renaming step → axisStep
open Construction.Displacement (step_mem negative_mem)

variable {a : Spacing} {f g : Site → ℝ} {B C : ℝ} {n : ℕ}

open Discrete.Cover.Interpolation (P)

variable (a : Spacing) (f : Site → ℝ) (z : Site) (i : Fin 3)

def quad (j : Fin 3) : ℝ := diff a i (diff a j f) z / 2

def cubic (j k : Fin 3) : ℝ := diff a k (diff a i (diff a j f)) z / 6

theorem quad_symm (j : Fin 3) : quad a f z j i = quad a f z i j := by
  rw [quad,quad,commute a f z j i]

theorem cubic_order (j k : Fin 3) :
    cubic a f z i j k = diff a i (diff a j (diff a k f)) z / 6 := by
  have he : diff a k (diff a j f) = diff a j (diff a k f) :=
    funext fun y => commute a f y k j
  rw [cubic,commute a (diff a j f) z k i,he]

theorem cubic_cycle (j k : Fin 3) : cubic a f z j k i = cubic a f z i j k :=
  (cubic_order a f z i j k).symm

theorem cubic_swap (j k : Fin 3) : cubic a f z j i k = cubic a f z i j k := by
  rw [cubic_order,cubic_order,commute a (diff a k f) z j i]

def constantError : ℝ :=
  f (z+axisStep i) - (f z + a.val * linear a f z i +
    a.val^2 * quad a f z i i + a.val^3 * cubic a f z i i i)

def linearError (j : Fin 3) : ℝ :=
  linear a f (z+axisStep i) j - (linear a f z j + (2*a.val)*quad a f z i j +
    (3*a.val^2)*cubic a f z i i j)

def quadError (j k : Fin 3) : ℝ :=
  quad a f (z+axisStep i) j k - (quad a f z j k + (3*a.val)*cubic a f z i j k)

def cubicError (j k l : Fin 3) : ℝ :=
  cubic a f (z+axisStep i) j k l - cubic a f z j k l

theorem poly_change :
    (fun p => poly a f (z+axisStep i) p - poly a f z p) =
      P a (z+axisStep i) (constantError a f z i) (linearError a f z i)
        (quadError a f z i) (cubicError a f z i) := by
  funext p
  change P a (z+axisStep i) (f (z+axisStep i)) (linear a f (z+axisStep i)) (quad a f (z+axisStep i))
    (cubic a f (z+axisStep i)) p - P a z (f z) (linear a f z) (quad a f z) (cubic a f z) p = _
  rw [translate a z p i _ _ (quad_symm a f z i) (cubic_cycle a f z i)
    (cubic_swap a f z i), subtract]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic
end
