module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Shell
import Mathlib.Tactic.Linarith

/-! Two separated shells are either ordered by inclusion of their interior balls or externally disjoint. -/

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

open Network.Diagram (shell_distance_iff shellNear)

namespace Ring

variable {a b : Ring}

theorem alternatives (ht : 1 ≤ t) (h : Disjoint (a.shell t) (b.shell t)) :
    a.Below t b ∨ b.Below t a ∨ a.Apart t b := by
  by_contra! hn
  obtain ⟨ha,hb,hc⟩ := hn
  rw [Below,radius_distance_comm] at hb
  rw [Below] at ha
  rw [Apart] at hc
  let d := ρ (a.pos-b.pos)
  let r := max b.hole (shellNear d a.hole (a.extent t))
  have hi := radius_order ht a
  have hj := radius_order ht b
  have h₀ : 0 ≤ d := radius_nn _
  have hh : r ≤ b.extent t := by
    unfold r shellNear d
    refine max_le hj.le (max_le (extent_pos ht b).le (max_le ?_ ?_)) <;>
      linarith only [hb,hc]
  have hu : r ≤ d+a.extent t := by
    unfold r shellNear
    refine max_le ?_ (max_le (add_nonneg h₀ (extent_pos ht a).le) (max_le ?_ ?_))
    · exact (le_of_not_ge ha)
    · linarith only [extent_pos ht a]
    · linarith only [hi,h₀]
  obtain ⟨w,hw,hv,he⟩ := (shell_distance_iff (Network.Volume.center a.pos) (Network.Volume.center b.pos)
    a.hole_pos.le hi.le r).mpr (by rw [Network.Volume.dist_center]; exact ⟨le_max_right ..,hu⟩)
  exact Set.disjoint_left.mp h (show w ∈ a.shell t from ⟨hw,hv⟩)
    (show w ∈ b.shell t from ⟨(le_max_left ..).trans he.ge,he.le.trans hh⟩)

theorem from_separation (ht : 1 ≤ t)
    (h : ¬ a.Below t b) (h' : ¬ b.Below t a)
    (hd : Disjoint (a.shell t) (b.shell t)) : a.Apart t b :=
  ((alternatives ht hd).resolve_left h).resolve_left h'

theorem Below.irrefl (ht : 1 ≤ t) (a : Ring) : ¬a.Below t a := by
  intro h
  linarith only [h.size ht,a.live]

theorem Below.close (h : a.Below t b) (ht : 1 ≤ t) {z : Point 2}
    (hz : z ∈ patch a.pos a.size) : ρ (z-b.pos) ≤ b.hole := by
  change ρ (z-a.pos) ≤ 2*a.size at hz
  rw [Below] at h
  linarith only [radius_triangle z a.pos b.pos,extent_large ht a,a.live,h,hz]

end Ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
