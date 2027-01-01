module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Pole
import Mathlib.Tactic.Linarith

/-! Transfer strict membership from an actual wing to a strict
score inequality on the reference circumference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Set Metric Real
open Crossing (meridian)

variable {θ d b r u : ℝ} {x : ℂ}

namespace Data

theorem common (h : Data θ d r) (b u : ℝ) : post θ d b r ∈ cap (θ,r) d u := by
  rw [h.disk,mem_ball]
  have ha := dist_triangle (post θ d b r) 0 (post θ d u r)
  rw [dist_zero_right,dist_zero_left,h.norm,h.norm] at ha
  change dist (post θ d b r) (post θ d u r) < size θ d r
  linarith only [ha,h.offset_bounds.2,h.range.1]

theorem negative (h : Data θ d r) (hx : x ∈ cap (θ,r) d b) (hn : x ∉ cap (θ,r) d u) :
    score θ d r (meridian θ d r b x) u < 0 := by
  have hp := h.common b u
  rw [h.disk] at hp hx hn
  have hh := outward hp hx hn
  exact sub_neg.mpr ((sq_lt_sq₀ (show 0 ≤ size θ d r by linarith only [h.range.1])
    dist_nonneg).mpr hh)

theorem positive (h : Data θ d r) (hx : x ∉ cap (θ,r) d b) (hn : x ∈ cap (θ,r) d u) :
    0 < score θ d r (meridian θ d r b x) u := by
  have hp := h.common b u
  rw [h.disk] at hp hx hn
  exact (power_pos (show 0 < size θ d r by linarith only [h.range.1])).mpr (inward hp hx hn)

end Data

namespace Scene

variable {t η C : ℝ}

theorem outer_notch (e : Scene θ d (2*t) η) (hc : 50000 ≤ C) (b : ℝ) :
    Sweep C η (fun r => cap (θ,r) d b) (fun r => join (θ,r) d (b-2*t) (b+2*t))
      (notch θ d b t (plus θ d b t)) := by
  have hk := plus_crossing e.base e.turn b t
  refine sweep e.base e.turn e.positive hc (hk.guide e.base e.turn e.half_turn b)
    (e.central hk b) (e.joined b) ?_ ?_
  · rintro r hr x ⟨hx,hn⟩
    have h := e.view hr
    have he : x ≠ post θ d b r := fun hh => hn (.inl (hh.symm ▸ h.common b _))
    exact (hk.plus_test h e.half_turn (h.exit_pos ..) he).mpr
      ⟨h.negative hx (fun h => hn (.inl h)),h.negative hx (fun h => hn (.inr h))⟩
  rintro r hr x ⟨hx,hn⟩ hm
  have h := e.view hr
  have he : x ≠ post θ d b r := fun hh => hn (hh.symm ▸ h.common b b)
  have hi := (hk.plus_test h e.half_turn (h.exit_pos ..) he).mp hm
  exact hx.elim (fun hp => hi.1.not_gt (h.positive hn hp))
    (fun hp => hi.2.not_gt (h.positive hn hp))

theorem inner_notch (e : Scene θ d (2*t) η) (hc : 50000 ≤ C) (b : ℝ) :
    Sweep C η (fun r => cap (θ,r) d (b-2*t) ∩ cap (θ,r) d (b+2*t))
      (fun r => cap (θ,r) d b) (notch θ d b t (minus θ d b t)) := by
  have hk := minus_crossing e.base e.turn b t
  refine sweep e.base e.turn e.positive hc (hk.guide e.base e.turn e.half_turn b)
    (e.met b) (e.central hk b) ?_ ?_
  · rintro r hr x ⟨hx,hn⟩
    have h := e.view hr
    have he : x ≠ post θ d b r := fun hh => hn (hh.symm ▸ h.common b b)
    exact (hk.minus_test h e.half_turn (neg_lt_zero.mpr (h.exit_pos ..)) he).mpr
      ⟨h.positive hn hx.1,h.positive hn hx.2⟩
  rintro r hr x ⟨hx,hn⟩ hm
  have h := e.view hr
  have he : x ≠ post θ d b r :=
    fun hh => hn ⟨hh.symm ▸ h.common b _,hh.symm ▸ h.common b _⟩
  have hi := (hk.minus_test h e.half_turn (neg_lt_zero.mpr (h.exit_pos ..)) he).mp hm
  exact hn ⟨of_not_not fun hp => hi.1.not_gt (h.negative hx hp),
    of_not_not fun hp => hi.2.not_gt (h.negative hx hp)⟩

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
