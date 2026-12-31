module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Band.Admission
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Away from the endpoint, a motion of longitude d loses at
most d times the signed horizontal coordinate. A change of the
right curvature by ten times d divided by q covers that loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Band

open Real Set Biarc Wing Tip
open Bridge (profile)
open Pivot.Tent (score_order)
open Refined.Latitude (widths_sin)
open scoped RealInnerProductSpace

variable {e θ r h d q w : ℝ} {z : ℂ}

namespace Plan

variable (p : Plan e θ r h d q w)
include p

theorem projection (z : ℂ) :
    |along (stereo z)| ≤ ‖stereo z-p.old.base‖ := by
  have hi := abs_real_inner_le_norm p.old.tangent (stereo z-p.old.base)
  rw [inner_sub_right,p.old.tb,sub_zero,p.old.norm_tangent,one_mul] at hi
  change |coord p.old (stereo z)| ≤ _ at hi
  rwa [p.axis,abs_neg] at hi

theorem move_cost (hz : z ∈ p.old.disk (4*w)) (ht : q < along (stereo z))
    (hu : z ∈ tube (θ,r) (-d) h) : 0 < p.old.score (bend r+drift d q) (stereo z) := by
  let x := along (stereo z)
  have hx : q < x := ht
  have hp := p.time.1
  have hq := p.length
  have hx' := hq.trans hx
  have hl := mul_pos hp hx'
  have hd : x ≤ ‖stereo z-p.old.base‖ := (le_abs_self _).trans (p.projection z)
  have hh : x ≤ 1/100 := hd.trans ((le_of_lt hz).trans (by linarith only [p.size]))
  have hf : cos r-d*x < altitude θ 0 (stereo z) := by
    by_cases hn : z ∈ tube (θ,r) 0 h
    · have hg : z ∈ gate p.old 0 := by
        change coord p.old (stereo z) < 0
        rw [p.axis]
        exact neg_neg_of_pos hx'
      have hi := p.old_cap hz hg hn
      rw [p.old_right,lt_div_iff₀ (widths_sin p.radius),zero_mul] at hi
      linarith only [hi,hl]
    have hg : z ∉ front (θ,r) h d x := fun he => (lt_irrefl x) (he.resolve_left hn).2
    exact (gain_of_front p.angle p.radius ⟨hp,by linarith only [hx,p.time.2,hq]⟩ hh
      p.arc.1 hu hg).deficit
  have hb : -(3*d*x) < p.old.score (bend r) (stereo z) := by
    rw [p.old_right,lt_div_iff₀ (widths_sin p.radius)]
    linarith only [hf,hl,mul_le_mul_of_nonneg_left (radius_bounds p.radius).1 hl.le]
  have hi : 5*d*x ≤ drift d q * ‖stereo z-p.old.base‖^2 / 2 := by
    rw [drift,div_mul_eq_mul_div,div_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx'.le hd 2) hp.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx.le hx'.le) hp.le]
  rw [p.old.score_chord _ (stereo_unit z)] at hb ⊢
  linarith only [hb,hi,hl]

theorem fill : slab p.old (4*w) (bend r) ⊆ tube (θ,r) 0 h := by
  have hs : -8 ≤ bend r := by linarith only [(right_bend p.radius).1]
  intro z hz
  apply p.into_old
  exact hz.2.elim (fun hh => lt_of_lt_of_le hh
    (score_order _ hs (stereo_unit z))) And.right

theorem read (hz : z ∈ front (θ,r) h d q) (hd : z ∈ p.old.disk (4*w))
    (hg : z ∈ gate p.old 0) : z ∈ slab p.old (4*w) (bend r+drift d q) := by
  refine ⟨hd,.inr ⟨hg,?_⟩⟩
  rcases hz with hh|hh
  · have hp := p.time.1
    have hq := p.length
    exact (p.old_cap hd hg hh).trans_le
      (score_order _ (le_add_of_nonneg_right (by unfold drift; positivity)) (stereo_unit z))
  exact p.move_cost hd hh.2 hh.1

end Plan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Band
end
