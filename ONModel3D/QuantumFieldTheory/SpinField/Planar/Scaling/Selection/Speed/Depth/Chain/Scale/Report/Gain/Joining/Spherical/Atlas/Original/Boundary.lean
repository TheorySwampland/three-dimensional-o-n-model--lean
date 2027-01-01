module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Original.Legal
import Mathlib.Tactic.Linarith

/-! A compact cell contains uniformly few legs above a chosen
positive aperture. This bound is independent of the diagram's arity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Metric MeasureTheory Finset
open scoped Classical

namespace Original
open Slot (Local)
variable {κ : Type} {F : Frame κ} {u τ : ℝ}
    {s : Resolution} {m : ℕ} {i : Fin (s.count m)}

namespace Guard

variable (g : Guard s m i τ F.protect)

def large (w : Family) := univ.filter (fun j => g.threshold < (w.2 j).first)

theorem few (h : Fit F) (hu : u < 1/2) :
    ∃ n : ℕ, ∀ w : Local F u, Plain w.val → (g.large w.val).card ≤ n := by
  have hk : IsCompact domain := isCompact_closedBall _ _
  obtain ⟨V,_,hv,hcover⟩ := finite_cover_balls_of_compact hk (half_pos g.pos)
  let _ := hv.fintype
  refine ⟨Fintype.card V,fun w hw => ?_⟩
  have hc (j : Fin w.val.1) : ∃ x : V, dist (w.val.2 j).center x.val < g.threshold / 2 := by
    obtain ⟨x,hx,hj⟩ := Set.mem_iUnion₂.mp (hcover (located h hu w j).1)
    exact ⟨⟨x,hx⟩,hj⟩
  choose f hf using hc
  rw [← Fintype.card_coe]
  refine Fintype.card_le_of_injective (fun j : g.large w.val => f j.val) ?_
  intro j k he
  by_contra hn
  have hj := (mem_filter.mp j.property).2
  have hk := (mem_filter.mp k.property).2
  have ha := protected_width h hw (Subtype.val_injective.ne hn)
  have hb := dist_triangle_right (w.val.2 j.val).center (w.val.2 k.val).center (f k.val).val
  have hh := hf j.val
  change f j.val = f k.val at he
  rw [he] at hh
  rw [dist_eq_norm] at hb
  have hu' := Current.Multiple.radius_le_norm ((w.val.2 j.val).center - (w.val.2 k.val).center)
  have hA (l : Fin w.val.1) := le_mul_of_one_le_left (w.val.2 l).first_pos.le h.one
  linarith only [hj,hk,ha,hb,hh,hf k.val,hu',hA j.val,hA k.val]

end Guard
end Original

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
