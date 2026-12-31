module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Meridian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The furthest cap seen from a contact disk is already present in
the new short tube. On the right this is the first cap. On the left
it is the cap on the same meridian as the observation point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open Real Set Biarc
open Refined.Latitude (belt widths sin_pos_belt)
open scoped RealInnerProductSpace

variable {θ r φ e s t h d w : ℝ} {y : Space} {z : ℂ}

theorem seam_window (he : e^2 = 1) (hy : ‖y‖ = 1)
    (hp : 4/5 ≤ sin φ) (hw : w ≤ 1/100)
    (hd : ‖y - (seamFrame he φ s).base‖ ≤ w) :
    |y 0 - cos φ| ≤ w ∧ 1/2 ≤ east s y ∧ |northward s y| ≤ w := by
  let f := seamFrame he φ s
  have h₀ : |y 0 - cos φ| ≤ w := (component (y - f.base) 0).trans hd
  have h₁ := abs_real_inner_le_norm f.tangent (y - f.base)
  rw [inner_sub_right,f.tb,sub_zero,f.norm_tangent,one_mul] at h₁
  have ht : ⟪f.tangent,y⟫ = -northward s y := seam_tangent he φ s y
  rw [ht,abs_neg] at h₁
  refine ⟨h₀,?_,h₁.trans hd⟩
  have hc := (chord_bound f.norm_base hy (hd.trans hw)).2
  rw [show ⟪f.base,y⟫ = altitude φ s y from seam_dot he φ s y,altitude] at hc
  have hz := abs_le.mp (show |cos φ * (y 0 - cos φ)| ≤ 1/100 by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (h₀.trans hw))
  by_contra! hn
  have hs : 0 < sin φ := by linarith only [hp]
  have hq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4/5) hp 2
  linarith only [hc,hz.2,hq,sin_sq_add_cos_sq φ,
    mul_lt_mul_of_pos_left hn hs,sin_le_one φ]

theorem east_start (hx : 0 ≤ east s y) (hv : northward s y ≤ 0)
    (hb : |northward s y| ≤ east s y) (ht : t ∈ Icc 0 (π+π/2)) :
    east (s+t) y ≤ east s y := by
  rw [east_add]
  by_cases hu : t ≤ π
  · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (sin_nonneg_of_nonneg_of_le_pi ht.1 hu) hv)).trans
      (mul_le_of_le_one_left hx (cos_le_one _))
  have hc := cos_nonpos_of_pi_div_two_le_of_le (by linarith only [hu,pi_pos]) ht.2
  refine (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg hc hx)).trans ?_
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans hb

def bearing (s : ℝ) (y : Space) := arctan (northward s y / east s y)

theorem bearing_range (hx : 1/2 ≤ east s y) (hv : 0 ≤ northward s y)
    (hb : |northward s y| ≤ w) : bearing s y ∈ Icc 0 (2*w) := by
  have hp : 0 < east s y := by linarith only [hx]
  have hn := div_nonneg hv hp.le
  refine ⟨arctan_nonneg.mpr hn,(arctan_le_self hn).trans ((div_le_iff₀ hp).mpr ?_)⟩
  rw [abs_of_nonneg hv] at hb
  linarith only [hb,mul_le_mul_of_nonneg_left hx (hv.trans hb)]

theorem east_bearing (hx : 0 < east s y) :
    0 < east (s+bearing s y) y ∧ northward (s+bearing s y) y = 0 := by
  have hc : 0 < cos (bearing s y) := cos_arctan_pos _
  have hu : sin (bearing s y) * east s y = northward s y * cos (bearing s y) := by
    have he : tan (bearing s y) = northward s y / east s y := tan_arctan _
    rw [tan_eq_sin_div_cos] at he
    exact (div_eq_div_iff hc.ne' hx.ne').mp he
  constructor
  · rw [east_add]
    apply add_pos_of_pos_of_nonneg (mul_pos hc hx)
    apply nonneg_of_mul_nonneg_left _ hx
    rw [mul_right_comm,hu,mul_right_comm,← sq]
    exact mul_nonneg (sq_nonneg _) hc.le
  have hm (a : ℝ) : northward (s+a) y = cos a*northward s y - sin a*east s y := by
    unfold northward east
    rw [sin_add,cos_add]
    ring
  rw [hm,hu,mul_comm,sub_self]

theorem east_max (hx : 0 < east s y) (t : ℝ) :
    east t y ≤ east (s+bearing s y) y := by
  obtain ⟨hp,hh⟩ := east_bearing hx
  conv_lhs => rw [show t = (s+bearing s y)+(t-(s+bearing s y)) by ring]
  rw [east_add,hh,mul_zero,add_zero]
  exact mul_le_of_le_one_left hp.le (cos_le_one _)

theorem remote_disjoint (he : e^2 = 1) (ht : θ ∈ belt) (hr : r ∈ widths)
    (hd : 0 ≤ d) (hw : w ≤ 1/100) (hh : 2*w ≤ h) :
    Disjoint (remote (θ,r) h d) ((seamFrame he (θ+e*r) (-d)).disk w) := by
  refine disjoint_left.mpr fun z hz ha => ?_
  obtain ⟨⟨s,hs,hz'⟩,hm⟩ := remote_altitude ht hr hz
  obtain ⟨-,hx,hv⟩ := seam_window he (stereo_unit z) (seam_bounds he ht hr).2 hw
    (s := -d) (le_of_lt ha)
  have hu (t : ℝ) (hi : t ∈ Icc (-d) h) (ha' : east s (stereo z) ≤ east t (stereo z)) :
      False := hz'.not_ge ((add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ha' (sin_pos_belt ht).le)).trans (hm t hi))
  rcases le_total (northward (-d) (stereo z)) 0 with hv'|hv'
  · have hh' : 0 ≤ w := (abs_nonneg _).trans hv
    refine hu (-d) ⟨le_rfl,by linarith only [hh,hd,hh']⟩ ?_
    have hi := east_start (by linarith only [hx] : 0 ≤ east (-d) (stereo z))
      hv' (hv.trans (by linarith only [hw,hx])) (t := s+d)
      ⟨add_nonneg hs.1 hd,by linarith only [hs.2]⟩
    rwa [show -d+(s+d) = s by ring] at hi
  have hi := bearing_range hx hv' hv
  exact hu _ ⟨le_add_of_nonneg_right hi.1,by linarith only [hi.2,hh,hd]⟩
    (east_max (by linarith only [hx] : 0 < east (-d) (stereo z)) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
end

/-! Near the advancing contact the tube is exactly the cut by two
tangent circles. The signed distance in height from a limiting
latitude detects the side of the complete ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open Real Set Biarc
open Refined.Latitude (belt widths sin_pos_belt widths_sin)
open scoped RealInnerProductSpace

variable {θ r e s t h d w : ℝ} {y : Space} {z : ℂ}

def latitudeGap (e θ r : ℝ) (y : Space) := e * (y 0 - cos (θ+e*r))

def factor (θ r s : ℝ) (y : Space) := sin θ * east s y + (cos r - cos θ * y 0)

theorem latitude_product (he : e^2 = 1) (hy : ‖y‖ = 1) (θ r s : ℝ) :
    latitudeGap e θ r y * (2*sin θ*sin r - latitudeGap e θ r y) =
      factor θ r s y * (altitude θ s y - cos r) + sin θ^2 * northward s y^2 := by
  calc
    _ = (sin θ*sin r)^2 - (y 0 - cos θ*cos r)^2 := by
      rw [latitudeGap,cos_add,signed_sin he,signed_cos he]
      linear_combination ((sin θ*sin r)^2 - (y 0 - cos θ*cos r + e*sin θ*sin r)^2) * he
    _ = _ := by
      unfold factor altitude
      linear_combination -(sin θ^2) * east_unit s y hy +
        (y 0^2-cos r^2) * sin_sq_add_cos_sq θ + sin θ^2 * sin_sq_add_cos_sq r

theorem latitude_gap_small (he : e^2 = 1) (h : |y 0 - cos (θ+e*r)| ≤ 1/100) :
    |latitudeGap e θ r y| ≤ 1/100 := by
  rw [latitudeGap,abs_mul,show |e| = 1 by
    rcases sq_eq_one_iff.mp he with h|h <;> simp [h],one_mul]
  exact h

theorem latitude_room (ht : θ ∈ belt) (hr : r ∈ widths) (hk : |latitudeGap e θ r y| ≤ 1/100) :
    1/2 < 2*sin θ*sin r - latitudeGap e θ r y := by
  have hb := (belt_bounds ht).2
  have hc := (radius_bounds hr).1
  linarith only [mul_le_mul hb hc (by norm_num) (sin_pos_belt ht).le,(abs_le.mp hk).2]

theorem factor_bounds (ht : θ ∈ belt) (hr : r ∈ widths) (hy : ‖y‖ = 1)
    (hx : 0 ≤ east s y) : factor θ r s y ∈ Ioc 0 3 := by
  have hh : |cos θ * y 0| ≤ 1/50 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((component y 0).trans_eq hy)).trans
      (belt_bounds ht).1
  have hu : east s y ≤ 1 := by
    nlinarith only [east_unit s y hy,sq_nonneg (y 0),sq_nonneg (northward s y)]
  unfold factor
  constructor
  · linarith only [(abs_le.mp hh).2,(radius_bounds hr).2.2,mul_nonneg (sin_pos_belt ht).le hx]
  · linarith only [(abs_le.mp hh).1,cos_le_one r,hu,mul_le_of_le_one_left hx (sin_le_one θ)]

theorem full_latitude (he : e^2 = 1) (ht : θ ∈ belt) (hr : r ∈ widths) (hy : ‖y‖ = 1)
    (hk : |latitudeGap e θ r y| ≤ 1/100) (hx : 0 < east s y) :
    cos r < altitude θ (s+bearing s y) y ↔ 0 < latitudeGap e θ r y := by
  obtain ⟨hp,hv⟩ := east_bearing hx
  have h := latitude_product he hy θ r (s+bearing s y)
  rw [hv,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at h
  have ha : 0 < 2*sin θ*sin r - latitudeGap e θ r y :=
    (by norm_num : (0:ℝ) < 1/2).trans (latitude_room ht hr hk)
  rw [← sub_pos,← mul_pos_iff_of_pos_left (factor_bounds ht hr hy hp.le).1,← h,
    mul_pos_iff_of_pos_right ha]

theorem contact_cut (he : e^2 = 1) (ht : θ ∈ belt) (hr : r ∈ widths)
    (hd : 0 ≤ d) (hw : w ≤ 1/100) (hh : 2*w ≤ h) (hl : h+d ≤ 1)
    (ha : z ∈ (seamFrame he (θ+e*r) (-d)).disk w) :
    z ∈ (seamFrame he (θ+e*r) (-d)).cut (bends e θ r) 0 ↔ z ∈ tube (θ,r) (-d) h := by
  let f := seamFrame he (θ+e*r) (-d)
  let y := stereo z
  have hy : ‖y‖ = 1 := stereo_unit z
  have hs := (seam_bounds he ht hr).2
  have hp : 0 < sin (θ+e*r) := by linarith only [hs]
  have hr' : ‖y - f.base‖ ≤ w := le_of_lt ha
  obtain ⟨hz,hx,hv⟩ := seam_window he hy hs hw (s := -d) hr'
  have hx' := (by norm_num : (0:ℝ) < 1/2).trans_le hx
  have hk := latitude_gap_small he (hz.trans hw)
  have hw' := (abs_nonneg _).trans hv
  obtain ⟨h₁,h₂,-⟩ := bends_core he ht hr
  rw [mem_tube_altitude ht hr]
  change y ∈ f.panel (bends e θ r) 0 ↔ ∃ s ∈ Icc (-d) h, cos r < altitude θ s y
  rw [f.panel_iff (h₁.trans (by norm_num)) (h₂.trans (by norm_num)) hy (hr'.trans hw),
    Frame.depth,show ⟪f.tangent,y⟫ = -northward (-d) y from seam_tangent he _ _ _]
  simp only [neg_nonpos]
  split
  next hv' =>
    have hi := bearing_range hx hv' hv
    change 0 < (seamFrame he (θ+e*r) (-d)).score (e*bend (θ+e*r)) y ↔ _
    rw [seam_left he _ _ _ hp.ne',lt_div_iff₀ hp,zero_mul]
    refine (full_latitude he ht hr hy hk hx').symm.trans ⟨fun h₀ =>
      ⟨_,⟨le_add_of_nonneg_right hi.1,by linarith only [hi.2,hd,hh]⟩,h₀⟩,?_⟩
    rintro ⟨s,-,h₀⟩
    exact h₀.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (east_max hx' s) (sin_pos_belt ht).le))
  next hv' =>
    change 0 < (seamFrame he (θ+e*r) (-d)).score (bend r) y ↔ _
    rw [seam_right he _ _ _ _ (widths_sin hr).ne',lt_div_iff₀ (widths_sin hr),zero_mul,sub_pos]
    refine ⟨fun h₀ => ⟨-d,⟨le_rfl,by linarith only [hw',hh,hd]⟩,h₀⟩,?_⟩
    rintro ⟨s,hs',h₀⟩
    have hi := east_start hx'.le (le_of_not_ge hv') (hv.trans (by linarith only [hw,hx]))
      (t := s+d) ⟨by linarith only [hs'.1],by linarith only [hs'.2,hl,pi_gt_three]⟩
    rw [show -d+(s+d) = s by ring] at hi
    exact h₀.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (sin_pos_belt ht).le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
end
