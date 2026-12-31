module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Wide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The coaxial disks supporting a pair of opposite changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

open Set Metric Real
open Bow.Fan (Chart Rim Wide Sweep)
open Latitude (widths belt)
open scoped ComplexConjugate

variable {g : Chart} {r b β θ : ℝ}

def normal (g : Chart) (r : ℝ) :=
  (g.radius r)⁻¹ • (Complex.I * (g.start r - g.center r))

def axis (g : Chart) (r b : ℝ) :=
  g.center r + b • normal g r

def size (g : Chart) (r b : ℝ) :=
  √((g.radius r)^2 + b^2)

def K (g : Chart) (r b : ℝ) := ball (axis g r b) (size g r b)

theorem normal_unit (hp : 0 < g.radius r) (he : dist (g.start r) (g.center r) = g.radius r) :
    ‖normal g r‖ = 1 := by
  rw [dist_eq_norm] at he
  rw [normal,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,norm_mul,
    Complex.norm_I,one_mul,he,inv_mul_cancel₀ hp.ne']

theorem size_pos (hp : 0 < g.radius r) (b : ℝ) : 0 < size g r b := by
  unfold size
  positivity

theorem K_zero (g : Chart) (r : ℝ) (hp : 0 < g.radius r) :
    K g r 0 = g.disk r := by
  rw [K,axis,size,Bow.Fan.Chart.disk,zero_smul,add_zero,sq (0:ℝ),zero_mul,add_zero,
    Real.sqrt_sq hp.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
