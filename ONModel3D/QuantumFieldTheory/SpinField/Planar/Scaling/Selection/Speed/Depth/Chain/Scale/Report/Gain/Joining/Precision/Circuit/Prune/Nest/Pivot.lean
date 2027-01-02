module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Move the reflection center into an empty part of the inner hole. Each child then stays a positive distance from the pole. -/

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

namespace Ring

def width (a : Ring) (k : Point 2 → ℝ) := k a.pos ^ 2 * a.size

def pivot (a : Ring) (f : Point 2 → Point 2) (k : Point 2 → ℝ) :=
  f a.pos + (a.width k/128) • up

theorem width_nn (a : Ring) (k : Point 2 → ℝ) : 0 ≤ a.width k :=
  mul_nonneg (sq_nonneg _) a.live.le

theorem width_pos (a : Ring) (hp : 0 < k a.pos) : 0 < a.width k :=
  mul_pos (pow_pos hp _) a.live

theorem pivot_eq (a : Ring) (f : Point 2 → Point 2) (k : Point 2 → ℝ) :
    ρ (a.pivot f k - f a.pos) = a.width k / 128 := by
  rw [pivot,add_sub_cancel_left,radius_smul (div_nonneg (width_nn _ _) (by positivity)),
    radius_up,mul_one]

end Ring

variable (h : Tame a.pos a.size f k)

namespace Tame

def sphere (h : Tame a.pos a.size f k) : Spacing :=
  ⟨a.width k/64,div_pos (a.width_pos h.center) (by norm_num)⟩

def view (h : Tame a.pos a.size f k) := Nest.recenter (a.pivot f k) h.sphere f

def lens (h : Tame a.pos a.size f k) := stretch h.sphere k

include h

theorem visual : Tame a.pos a.size h.view h.lens :=
  h.recenter _ _

theorem view_radius (z : Point 2) :
    ρ (h.view z) = ρ (f z-a.pivot f k)/h.sphere.val := by
  rw [view,Nest.recenter,radius_smul (inv_pos.mpr h.sphere.property).le,div_eq_inv_mul]

theorem child_view (ht : 1 ≤ t) (hb : b.Below t a) (hz : z ∈ patch b.pos b.size) :
    1/4 ≤ ρ (h.view z) ∧ ρ (h.view z) ≤ 3/4 := by
  have hs := h.image_distance (hb.subset ht hz) (self_mem h.radius.le _)
  have he : ρ (f z-f a.pos) ≤ 2*(a.width k/10^7) :=
    hs.trans ((mul_le_mul_of_nonneg_left (hb.close ht hz) (by positivity)).trans_eq
      (by rw [Ring.width,Ring.hole]; ring))
  have h₁ := radius_triangle (f z) (f a.pos) (a.pivot f k)
  have h₂ := radius_triangle (a.pivot f k) (f z) (f a.pos)
  rw [radius_distance_comm (f a.pos),Ring.pivot_eq] at h₁
  rw [Ring.pivot_eq,radius_distance_comm (a.pivot f k)] at h₂
  rw [h.view_radius,le_div_iff₀ h.sphere.property,div_le_iff₀ h.sphere.property]
  change 1/4*(a.width k/64) ≤ _ ∧ _ ≤ 3/4*(a.width k/64)
  constructor <;> linarith only [he,h₁,h₂,a.width_pos h.center]

theorem parent_zone (hz : z ∈ a.zone) :
    2*h.sphere.val ≤ ρ (f z-a.pivot f k) ∧ ρ (f z-a.pivot f k) < 3*a.width k := by
  have hm := self_mem h.radius.le a.pos
  have hu := h.image_distance (a.zone_subset hz) hm
  have hl := h.scale_distance (a.zone_subset hz) hm
  have h₁ := radius_triangle (f z) (f a.pos) (a.pivot f k)
  have h₂ := radius_triangle (f z) (a.pivot f k) (f a.pos)
  rw [radius_distance_comm (f a.pos),Ring.pivot_eq] at h₁
  rw [Ring.pivot_eq] at h₂
  have ha : a.width k/8 ≤ 2*ρ (f z-f a.pos) := by
    rw [Ring.width,mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hz.1 (sq_nonneg _)).trans hl
  have hd : ρ (f z-f a.pos) ≤ 2*a.width k := by
    rw [Ring.width,← mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_left hz.2.le (by positivity))
  change 2*(a.width k/64) ≤ _ ∧ _
  constructor <;> linarith only [ha,hd,h₁,h₂,a.width_pos h.center]

end Tame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
