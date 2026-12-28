module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Lattice.Arc

/-! The two added pieces lie a positive distance apart. The bound
is linear in the active radius and uniform over the radius ratios
in the latitude patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Lattice

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop


namespace Direction

variable {d r a b x u y : ℝ} {z w : ℂ}

def side (z : ℂ) (x : ℝ) := z.im * cos x - z.re * sin x

private theorem projection_shift (z : ℂ) (x v : ℝ) :
    projection z (x+v) = projection z x * cos v + side z x * sin v := by
  simp only [projection,side,sin_add,cos_add]
  ring

private theorem side_shift (z : ℂ) (x v : ℝ) :
    side z (x+v) = side z x * cos v - projection z x * sin v := by
  simp only [projection,side,sin_add,cos_add]
  ring

theorem side_le (z w : ℂ) (x : ℝ) : side w x - side z x ≤ dist z w := by
  have he : (rotation (Circle.exp (-x)) (w-z)).im = side w x - side z x := by
    rw [rotation_apply, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [side, cos_neg, sin_neg, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.add_re, Complex.sub_im, Complex.sub_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [← he, dist_comm, dist_eq_norm]
  exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans_eq
    ((rotation (Circle.exp (-x))).norm_map _))

private theorem height (h : Gap d r) (ha : dist z (orbit d a) < r) :
    r/4 < projection z a := by
  apply (mul_lt_mul_iff_right₀ (mul_pos zero_lt_two h.large)).mp
  refine lt_of_le_of_lt ?_ (h.near_iff.mp ha)
  have hb : 0 ≤ (d+r)*(d-3*r/2) := mul_nonneg (add_nonneg h.large.le h.pos.le)
    (by linarith only [h.margin])
  linarith only [hb, sq_nonneg r, sq_nonneg ‖z‖]


private theorem sign (h : Gap d r) (ha : dist z (orbit d a) < r)
    (hx : r ≤ dist z (orbit d x)) (hc : 0 ≤ cos (a-x)) :
    0 < side z x * sin (a-x) := by
  have hn := mt h.near_iff.mpr (not_lt.mpr hx)
  have hp := (mul_lt_mul_iff_right₀ (mul_pos zero_lt_two h.large)).mp
    ((not_lt.mp hn).trans_lt (h.near_iff.mp ha))
  have he := projection_shift z x (a-x)
  rw [add_sub_cancel] at he
  have hm : projection z x * cos (a-x) < projection z a := by
    rcases le_total 0 (projection z x) with hh | hh
    · exact (mul_le_of_le_one_right hh (cos_le_one _)).trans_lt hp
    exact (mul_nonpos_of_nonpos_of_nonneg hh hc).trans_lt
      ((div_pos h.pos (by norm_num)).trans (height h ha))
  linarith only [he, hm]

private theorem nearby (h : Gap d r) (ha : dist z (orbit d a) < r)
    (hb : dist w (orbit d b) < r) (hl : b-a ≤ π + π/2) (hz : dist z w < r/16) :
    b-a < π/2 := by
  have ht : dist (orbit d a) (orbit d b) < 33*r/16 := by
    linarith only [ha,hb,hz,dist_comm z (orbit d a),
      dist_triangle (orbit d a) z w,dist_triangle (orbit d a) w (orbit d b)]
  have hr := h.pos
  have hs := (sq_lt_sq₀ dist_nonneg (by positivity : 0 ≤ 33*r/16)).mpr ht
  rw [chord_sq h.large] at hs
  by_contra! hn
  have hc := cos_nonpos_of_pi_div_two_le_of_le hn hl
  have hu := pow_le_pow_left₀ (show 0 ≤ 3*r by positivity) h.margin 2
  linarith only [hs,hu,sq_pos_of_pos hr,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) hc]

private theorem cross (h : Gap d r) (hu : 0 ≤ u) (hub : x+u ≤ b)
    (hl : b-x < π/2) (hb : dist w (orbit d b) < r)
    (hw : 0 ≤ side w (x+u)) :
    r/16 * sin u ≤ side w x := by
  have hs := sin_nonneg_of_nonneg_of_le_pi hu (by linarith only [hub,hl,pi_pos])
  have hc : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩
  rw [side_shift] at hw
  have hs' : 0 ≤ sin (b-x) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hc' : 0 ≤ cos (b-x) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hl.le⟩
  have hr := h.pos
  by_contra! hlt
  have hv := hlt.trans_le (mul_le_of_le_one_right (by positivity) (sin_le_one _))
  have he := projection_shift w x (b-x)
  rw [add_sub_cancel] at he
  have hm := (mul_le_mul_of_nonneg_right hv.le hs').trans
    (mul_le_of_le_one_right (by positivity) (sin_le_one _))
  have hh : r/16 ≤ projection w x := by
    by_contra! hp
    have := (mul_le_mul_of_nonneg_right hp.le hc').trans
      (mul_le_of_le_one_right (by positivity) (cos_le_one _))
    linarith only [hr,he,hm,this,height h hb]
  have he' := nonneg_of_mul_nonneg_left
    ((mul_nonneg ((by positivity : 0 ≤ r/16).trans hh) hs).trans (sub_nonneg.mp hw)) hc
  exact hlt.not_ge ((mul_le_mul_of_nonneg_right hh hs).trans
    ((sub_nonneg.mp hw).trans (mul_le_of_le_one_right he' (cos_le_one _))))

theorem distance (h : Gap d r) (hx : 0 ≤ x) (hu : 0 ≤ u) (ht : x+u+y ≤ π + π/2)
    (hz : z ∈ (ends d r x u y).left) (hw : w ∈ (ends d r x u y).right) :
    r/16 * sin u ≤ dist z w := by
  obtain ⟨⟨a,⟨ha,ha'⟩,hd⟩,hz'⟩ := And.intro (mem.mp hz.1) hz.2
  obtain ⟨⟨b,⟨hb,hb'⟩,he⟩,hw'⟩ := And.intro (mem.mp hw.1) hw.2
  have hub : x+u < b := lt_of_not_ge fun hbu =>
    hw' (mem.mpr ⟨b,⟨hx.trans hb,hbu⟩,he⟩)
  have hax : a < x := lt_of_not_ge fun hxa =>
    hz' (mem.mpr ⟨a,⟨hxa,ha'.trans (hub.le.trans hb')⟩,hd⟩)
  have hr := h.pos
  by_contra! hlt
  have hv := nearby h hd he (by linarith only [ht,hb',ha])
    (hlt.trans_le (mul_le_of_le_one_right (by positivity) (sin_le_one _)))
  have hz₀ : r ≤ dist z (orbit d x) :=
    le_of_not_gt fun hx => hz' (mem.mpr ⟨x,⟨le_rfl,hb.trans hb'⟩,hx⟩)
  have hw₀ : r ≤ dist w (orbit d (x+u)) :=
    le_of_not_gt fun hx => hw' (mem.mpr ⟨x+u,⟨ha.trans ha',le_rfl⟩,hx⟩)
  have hleft : side z x ≤ 0 := by
    have hs := sign h hd hz₀ (cos_nonneg_of_mem_Icc ⟨by linarith,by linarith [pi_pos]⟩)
    have hn := sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr hax.le) (by linarith [pi_pos])
    exact le_of_not_gt fun hp => hs.not_ge (mul_nonpos_of_nonneg_of_nonpos hp.le hn)
  have hright : 0 ≤ side w (x+u) := by
    have hs := sign h he hw₀ (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],by linarith⟩)
    have hn := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hub.le) (by linarith [pi_pos])
    exact le_of_not_gt fun hp => hs.not_ge (mul_nonpos_of_nonpos_of_nonneg hp.le hn)
  exact hlt.not_ge ((cross h hu hub.le (by linarith) he hright).trans
    (by linarith only [hleft,side_le z w x]))

end Direction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Lattice
end
