module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Band.Plan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Inside the old disk every point of the entire sweep lies
below the common latitude. On the advancing side the far test
is absent, and a cap is tested by its initial longitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Band

open Real Set Biarc Wing Tip
open Refined.Latitude (belt widths sin_pos_belt widths_sin)

def witness (θ r : ℝ) (y : Space) := ∃ s : ℝ, cos r < altitude θ s y

variable {e θ r h d q w u v s : ℝ} {y : Space} {z : ℂ}

theorem first_cap (ht : θ ∈ belt) (hy : ‖y‖ = 1) (he : e^2 = 1)
    (hr : r ∈ widths) (hd : ‖y-(seamFrame he (θ+e*r) u).base‖ ≤ 1/100)
    (hn : northward u y ≤ 0) (hs : s ∈ Icc u (u+(π+π/2))) (hh : cos r < altitude θ s y) :
    cos r < altitude θ u y := by
  obtain ⟨_,hx,hv⟩ := seam_window he hy (seam_bounds he ht hr).2 le_rfl hd
  have hi := east_start (by linarith only [hx] : 0 ≤ east u y) hn
    (hv.trans (by linarith only [hx])) (t := s-u)
    ⟨sub_nonneg.mpr hs.1,by linarith only [hs.2]⟩
  rw [show u+(s-u) = s by ring] at hi
  exact hh.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (sin_pos_belt ht).le))

namespace Plan

variable (p : Plan e θ r h d q w)
include p

theorem old_side (hz : z ∈ p.old.disk (4*w)) :
    ‖stereo z-(seamFrame p.sign (θ+e*r) 0).base‖ ≤ 1/100 := by
  have hh : ‖stereo z-p.old.base‖ ≤ 1/100 :=
    (le_of_lt hz).trans (by linarith only [p.size])
  rw [old,contact,neg_zero] at hh
  exact hh

theorem old_below (hz : z ∈ p.old.disk (4*w)) (ha : witness θ r (stereo z)) :
    0 < p.old.score (bends e θ r).1 (stereo z) := by
  obtain ⟨s,hs⟩ := ha
  have hφ := (seam_bounds p.sign p.angle p.radius).2
  obtain ⟨hk,hx,_⟩ := seam_window p.sign (stereo_unit z) hφ le_rfl (p.old_side hz)
  have hh := full_latitude p.sign p.angle p.radius (stereo_unit z)
    (latitude_gap_small p.sign hk) (by linarith only [hx] : 0 < east 0 (stereo z))
  have hp : 0 < sin (θ+e*r) := by linarith only [hφ]
  have hi := hh.mp (hs.trans_le (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (east_max (by linarith only [hx] :
      0 < east 0 (stereo z)) s) (sin_pos_belt p.angle).le)))
  rw [p.left_eq,fresh,contact,bends,seam_left p.sign _ _ _ hp.ne']
  exact div_pos hi hp

theorem no_remote :
    Disjoint (remote (θ,r) h d ∩ p.old.disk (4*w)) (gate p.old 0) := by
  refine disjoint_left.mpr fun z hz ht => ?_
  obtain ⟨⟨s,hs,hi⟩,hn⟩ := remote_altitude p.angle p.radius hz.1
  have he : northward 0 (stereo z) ≤ 0 := by
    change coord p.old (stereo z) < 0 at ht
    rw [p.axis,along] at ht
    simp only [northward,cos_zero,sin_zero,one_mul,zero_mul,sub_zero]
    linarith only [ht]
  exact (first_cap p.angle (stereo_unit z) p.sign p.radius (p.old_side hz.2) he
    ⟨hs.1,by linarith only [hs.2,p.time.1]⟩ hi).not_ge
    (hn _ ⟨neg_nonpos.mpr p.time.1.le,p.arc.1⟩)

theorem old_cap (hz : z ∈ p.old.disk (4*w)) (ht : z ∈ gate p.old 0)
    (hu : z ∈ tube (θ,r) 0 h) : 0 < p.old.score (bend r) (stereo z) := by
  obtain ⟨s,hs,hi⟩ := (mem_tube_altitude p.angle p.radius).mp hu
  have he : northward 0 (stereo z) ≤ 0 := by
    change coord p.old (stereo z) < 0 at ht
    rw [p.axis,along] at ht
    simp only [northward,cos_zero,sin_zero,one_mul,zero_mul,sub_zero]
    linarith only [ht]
  rw [p.old_right]
  exact div_pos (sub_pos.mpr (first_cap p.angle (stereo_unit z) p.sign p.radius
    (p.old_side hz) he ⟨hs.1,by linarith only [p.arc.2,hs.2,pi_gt_three]⟩ hi))
    (widths_sin p.radius)

theorem new_cap (hz : z ∈ p.fresh.disk (2*w)) (ht : 0 < coord p.fresh (stereo z))
    (hu : z ∈ tube (θ,r) (-d) h) : 0 < p.fresh.score (bend r) (stereo z) := by
  obtain ⟨s,hs,hi⟩ := (mem_tube_altitude p.angle p.radius).mp hu
  rw [p.direct] at ht
  have hh : d ≤ 1 := by linarith only [p.time.2,p.span,p.size]
  have hd : ‖stereo z-p.fresh.base‖ ≤ 1/100 :=
    (le_of_lt hz).trans (by linarith only [p.size])
  rw [p.new_right]
  exact div_pos (sub_pos.mpr (first_cap p.angle (stereo_unit z) p.sign p.radius
    hd (neg_pos.mp ht).le ⟨hs.1,by linarith only [p.arc.2,hs.2,hh,pi_gt_three]⟩ hi))
    (widths_sin p.radius)

theorem into_old (hz : 0 < p.old.score (bend r) (stereo z)) : z ∈ tube (θ,r) 0 h := by
  rw [p.old_right,lt_div_iff₀ (widths_sin p.radius),zero_mul] at hz
  exact (mem_tube_altitude p.angle p.radius).mpr ⟨0,⟨le_rfl,p.arc.1⟩,sub_pos.mp hz⟩

theorem into_new (hz : 0 < p.fresh.score (bend r) (stereo z)) :
    z ∈ tube (θ,r) (-d) h := by
  rw [p.new_right,lt_div_iff₀ (widths_sin p.radius),zero_mul] at hz
  exact (mem_tube_altitude p.angle p.radius).mpr
    ⟨-d,⟨le_rfl,(neg_nonpos.mpr p.time.1.le).trans p.arc.1⟩,sub_pos.mp hz⟩

end Plan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Band
end
