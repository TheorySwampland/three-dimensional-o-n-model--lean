module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Outside the small crescent the boundary is exactly the original circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric Biarc Filter
open Latitude (widths belt)
open scoped Pointwise RealInnerProductSpace Topology

variable {a r u θ s b v d : ℝ} {w z : ℂ} {x : Space}

namespace Plane

theorem visible (d : Plane a r u) : -(2/3:ℝ) ≤ d.frame.base 0 := by
  have he : |d.frame.base 0-cos r| ≤ 2*a :=
    (component (d.frame.base-reference r) 0).trans d.center_near
  linarith only [(abs_le.mp he).1,(band d.radius).cos_range.1,d.small.2]

theorem inside (d : Plane a r u) (w : ℂ) :
    0 < d.frame.score (Tip.bend u) (stereo w) ↔ w ∈ cap a r u := by
  rw [d.score,div_pos_iff_of_pos_right (mul_pos d.level_pos d.sin_pos),mem_mark d]

theorem quadratic (d : Plane a r u) (hw : w ∈ left a r \ right a r) :
    |d.frame.score (Tip.bend u) (stereo w)| ≤ 10*a^2 := by
  rw [d.score,abs_div,abs_of_pos (mul_pos d.level_pos d.sin_pos),
    div_le_iff₀ (mul_pos d.level_pos d.sin_pos)]
  linarith only [near_plane d hw,mul_le_mul_of_nonneg_left d.height.1 (sq_nonneg a),
    sq_nonneg a]

theorem localize (d : Plane a r u) (hw : w ∈ left a r \ right a r) :
    ‖stereo w-d.frame.base‖ ≤ 100*a := by
  have he := dist_triangle (stereo w) (reference r) d.frame.base
  rw [dist_comm (reference r),dist_eq_norm,dist_eq_norm,dist_eq_norm] at he
  linarith only [he,d.center_near,short d.small d.radius hw,d.small.1]

variable {F E : Set ℂ} {l : ℝ}

theorem shoulder (d : Plane a r u) (hF : cap a r u \ F ⊆ left a r \ right a r)
    (hE : E \ cap a r u ⊆ left a r \ right a r) (l : ℝ) :
    Terminal.Shoulder 100 a l (Tip.bend u) (Tip.bend u) (anchor r) F E d.frame d.frame := by

  refine ⟨d.visible,?_,⟨rfl,.inl ⟨rfl,le_rfl⟩⟩,?_,?_⟩
  · rw [anchor_stereo d.radius,norm_sub_rev]
    linarith only [d.center_near,d.small.1]
  · intro z _ hz
    have hp : Terminal.profile d.frame d.frame (Tip.bend u) (Tip.bend u) (stereo z) =
        d.frame.score (Tip.bend u) (stereo z) := by simp [Terminal.profile]
    rw [hp]
    constructor
    · intro h
      by_contra hn
      exact hz.not_ge (d.localize (hF ⟨(d.inside z).mp h,hn⟩))
    intro h he
    have hn : z ∉ cap a r u := fun hf => h.not_ge ((d.inside z).mpr hf).le
    exact hz.not_ge (d.localize (hE ⟨he,hn⟩))
  intro z _
  constructor
  · intro h
    by_contra hn
    have hp : 0 < d.frame.score (Tip.bend u) (stereo z) :=
      lt_of_le_of_lt (by positivity) h
    have hh := d.quadratic (hF ⟨(d.inside z).mp hp,hn⟩)
    linarith only [h,(abs_le.mp hh).2,sq_nonneg a]
  intro h he
  have hn : z ∉ cap a r u := fun hf =>
    (lt_of_lt_of_le h (neg_nonpos.mpr (by positivity))).not_ge ((d.inside z).mpr hf).le
  have hh := d.quadratic (hE ⟨he,hn⟩)
  linarith only [h,(abs_le.mp hh).1,sq_nonneg a]

end Plane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
end
