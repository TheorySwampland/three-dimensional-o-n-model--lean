module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Spread
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Make the four reading radii explicit, including the slack for lattice rounding. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest

open QFTInfra.Foundation (Point)
open QFTInfra.CFT (inversion)
open Network.Diagram (radius_triangle radius_distance_comm)
open Stress.Geometry (radius_smul radius_pos)
open Critical (Spacing)
open scoped Classical

local notation "ρ" => QFTInfra.Foundation.radius (d := 2)

variable {x y z u v : Point 2} {r R t : ℝ} {f : Point 2 → Point 2} {k : Point 2 → ℝ}

open Network.Mobius (up radius_up)
variable {a b c : Ring}

namespace Tame

variable (h : Tame a.pos a.size f k)

def entry (h : Tame a.pos a.size f k) : Spacing :=
  ⟨2*h.sphere.val,mul_pos zero_lt_two h.sphere.property⟩

def support (h : Tame a.pos a.size f k) : Spacing :=
  ⟨3*a.width k,mul_pos (by norm_num) (a.width_pos h.center)⟩

def localRadius (h : Tame a.pos a.size f k) : Spacing :=
  ⟨4*a.width k,mul_pos (by norm_num) (a.width_pos h.center)⟩

def mirrorRadius (h : Tame a.pos a.size f k) (n : ℕ) : Spacing :=
  ⟨2*(2:ℝ)^n*h.localRadius.val,mul_pos (by positivity) h.localRadius.property⟩

def terminal (h : Tame a.pos a.size f k) (ht : 1 ≤ t) : Spacing :=
  ⟨a.spread t k,a.spread_pos ht h.center⟩

include h

theorem entry_le : h.entry.val ≤ h.localRadius.val := by
  change 2*(a.width k/64) ≤ 4*a.width k
  linarith only [a.width_pos h.center]

theorem support_lt : h.support.val < h.localRadius.val :=
  mul_lt_mul_of_pos_right (show (3:ℝ) < 4 by norm_num) (a.width_pos h.center)

theorem support_terminal (ht : 1 ≤ t) : h.support.val < (h.terminal ht).val := by
  refine lt_of_lt_of_le ?_ (a.spread_large ht k)
  exact mul_lt_mul_of_pos_right (show (3:ℝ) < 16 by norm_num) (a.width_pos h.center)

theorem transfer_size (n : ℕ) :
    h.localRadius.val = (h.mirrorRadius n).val/2 * ((2:ℝ)⁻¹ ^ n) := by
  change _ = 2*(2:ℝ)^n*h.localRadius.val/2 * _
  rw [mul_assoc,mul_div_cancel_left₀ _ two_ne_zero,mul_comm ((2:ℝ)^n),inv_pow,
    mul_assoc,mul_inv_cancel₀ (by positivity : (2:ℝ)^n ≠ 0),mul_one]

theorem base_in (n : ℕ) : h.localRadius.val ≤ (h.mirrorRadius n).val/2 := by
  change _ ≤ 2*(2:ℝ)^n*h.localRadius.val/2
  rw [mul_assoc,mul_div_cancel_left₀ _ two_ne_zero]
  exact le_mul_of_one_le_left h.localRadius.property.le (one_le_pow₀ one_le_two)

theorem buffer (n : ℕ) (ht : 1 < (2:ℝ)^n) :
    2*(h.mirrorRadius n).val < (h.terminal ht.le).val ∧
      (2:ℝ)^n*(h.mirrorRadius n).val < (h.terminal ht.le).val := by
  let v := (2:ℝ)^n
  have hd := a.width_pos h.center
  have hv : 1 < v := ht
  change 2*(2*v*(4*a.width k)) < 16*v^2*a.width k ∧
    v*(2*v*(4*a.width k)) < 16*v^2*a.width k
  have he : v < v^2 := by nlinarith only [hv]
  constructor <;> linarith only [mul_lt_mul_of_pos_right he hd,
    mul_pos (one_pos.trans hv) hd]

end Tame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
