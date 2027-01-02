module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Spread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A single reflected copy of the entire array is disjoint from the original. Disjoint siblings remain separated in that copy. -/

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

variable (h : Tame a.pos a.size f k) (ht : 1 ≤ t)
include h ht

theorem view_low (hb : b.Below t a) : 1/4 ≤ ρ (h.view b.pos) :=
  (h.child_view ht hb (self_mem b.live.le _)).1

theorem view_high (hb : b.Below t a) : ρ (h.view b.pos) ≤ 3/4 :=
  (h.child_view ht hb (self_mem b.live.le _)).2

omit h in
theorem child_center (hb : b.Below t a) : b.pos ∈ patch a.pos a.size :=
  hb.subset ht (self_mem b.live.le _)

theorem view_ne_zero (hb : b.Below t a) : h.view b.pos ≠ 0 := by
  intro he
  have hh := h.view_low ht hb
  rw [he] at hh
  norm_num [QFTInfra.Foundation.radius] at hh

theorem reflected_large (hb : b.Below t a) : 1 ≤ ρ (h.reflected b.pos) := by
  have hh := h.view_high ht hb
  have hp := radius_pos (h.view_ne_zero ht hb)
  rw [reflected,Function.comp_apply,inversion,radius_smul (inv_nonneg.mpr (sq_nonneg _))]
  rw [show (ρ (h.view b.pos)^2)⁻¹ * ρ (h.view b.pos) = (ρ (h.view b.pos))⁻¹ by field_simp]
  exact (one_le_inv₀ hp).mpr (by linarith only [hh])

theorem reciprocal_compare (hb : b.Below t a) (hc : c.Below t a) :
    h.reciprocal b.pos ≤ 8*h.reciprocal c.pos := by
  have hb₀ := child_center ht hb
  have hc₀ := child_center ht hc
  have hm := h.visual.compare hb₀ hc₀
  have hh := h.visual.positive _ hc₀
  have hu := h.visual.positive _ hb₀
  rw [reciprocal,reciprocal,← mul_div_assoc,div_le_div_iff₀
    (radius_pos (h.view_ne_zero ht hb)) (radius_pos (h.view_ne_zero ht hc))]
  linarith only [mul_le_mul_of_nonneg_left (h.view_high ht hc) hu.le,
    mul_le_mul_of_nonneg_left (h.view_low ht hb) hh.le,hm,hh]

theorem reflected_apart (hb : b.Below t a) (hc : c.Below t a) (hd : b.Apart t c) :
    30*(b.spread t h.reciprocal+c.spread t h.reciprocal) <
      ρ (b.pivot h.reflected h.reciprocal-c.pivot h.reflected h.reciprocal) := by
  refine hd.moves ht (h.returning ht hb).center (h.returning ht hc).center
    (h.reciprocal_compare ht hb hc) (h.reciprocal_compare ht hc hb) ?_
  rw [reflected,Function.comp_apply,Function.comp_apply,Current.SpinOne.inversion_radius
    (h.view_ne_zero ht hb) (h.view_ne_zero ht hc),
    h.visual.metric _ (child_center ht hb) _ (child_center ht hc),reciprocal,reciprocal]
  ring

theorem mixed_apart (hb : b.Below t a) (hc : c.Below t a) :
    30*(b.spread t h.lens+c.spread t h.reciprocal) <
      ρ (b.pivot h.view h.lens-c.pivot h.reflected h.reciprocal) := by
  have h₁ := radius_triangle (b.pivot h.view h.lens) (h.view b.pos) 0
  have h₂ := radius_triangle (c.pivot h.reflected h.reciprocal) (b.pivot h.view h.lens) 0
  have h₃ := radius_triangle (h.reflected c.pos) (c.pivot h.reflected h.reciprocal) 0
  rw [sub_zero,sub_zero,Ring.pivot_eq] at h₁
  rw [sub_zero,sub_zero,radius_distance_comm (c.pivot h.reflected h.reciprocal)] at h₂
  rw [sub_zero,sub_zero,radius_distance_comm (h.reflected c.pos),Ring.pivot_eq] at h₃
  have hu := Ring.spread_large ht b h.lens
  have hv := Ring.spread_large ht c h.reciprocal
  unfold Ring.spread at hu hv ⊢
  linarith only [h₁,h₂,h₃,hu,hv,h.view_high ht hb,h.reflected_large ht hc,
    h.lens_tiny ht hb,h.reflected_tiny ht hc]

end Tame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
