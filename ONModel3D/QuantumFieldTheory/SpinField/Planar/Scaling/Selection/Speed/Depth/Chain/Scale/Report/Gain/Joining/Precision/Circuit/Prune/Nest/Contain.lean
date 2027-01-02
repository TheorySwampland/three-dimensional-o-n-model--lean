module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Radii
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each shifted child ball fits in the parent prediction radius, and all incoming tests are strictly inside the first cut. -/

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
include h

theorem includes_child (ht : 1 ≤ t) (hb : b.Below t a) (hz : z ∈ patch b.pos b.size) :
    ρ (f z - a.pivot f k) < h.sphere.val := by
  have hv := (h.child_view ht hb hz).2
  rw [h.view_radius,div_le_iff₀ h.sphere.property] at hv
  exact hv.trans_lt (mul_lt_of_lt_one_left h.sphere.property (by norm_num))

theorem child_fit (ht : 1 ≤ t) (hb : b.Below t a) :
    ρ (b.pivot f k - a.pivot f k) + 8*b.spread t k < 4*a.width k := by
  have hd := h.includes_child ht hb (self_mem b.live.le _)
  change ρ (f b.pos - a.pivot f k) < a.width k / 64 at hd
  have hh := radius_triangle (b.pivot f k) (f b.pos) (a.pivot f k)
  rw [Ring.pivot_eq] at hh
  have hv := Ring.spread_large ht b k
  unfold Ring.spread at hv ⊢
  linarith only [h.tiny ht hb,hv,hd,hh,a.width_pos h.center]

theorem child_inside (n : ℕ) (hb : b.Below ((2:ℝ)^n) a) :
    ρ (b.pivot f k - a.pivot f k) + 8*b.spread ((2:ℝ)^n) k < (h.mirrorRadius n).val :=
  (h.child_fit (one_le_pow₀ one_le_two) hb).trans_le
    ((h.base_in n).trans (half_le_self (h.mirrorRadius n).property.le))

theorem image_band :
    f '' a.zone ⊆ {z | ρ (z-a.pivot f k) < h.support.val} := by
  rintro _ ⟨z,hz,rfl⟩
  exact (h.parent_zone hz).2

theorem image_child (ht : 1 ≤ t) (hb : b.Below t a) :
    f '' b.zone ⊆ {z | ρ (z-a.pivot f k) < h.sphere.val} := by
  rintro _ ⟨z,hz,rfl⟩
  exact h.includes_child ht hb (b.zone_subset hz)

theorem image_descendant (ht : 1 ≤ t) (hb : b = a ∨ b.Below t a) :
    f '' b.zone ⊆ {z | ρ (z-a.pivot f k) < h.support.val} := by
  rcases hb with rfl | he
  · exact h.image_band
  intro z hz
  have hi : ρ (z-a.pivot f k) < h.sphere.val := h.image_child ht he hz
  refine hi.trans ?_
  change a.width k/64 < 3*a.width k
  linarith only [a.width_pos h.center]

end Tame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
