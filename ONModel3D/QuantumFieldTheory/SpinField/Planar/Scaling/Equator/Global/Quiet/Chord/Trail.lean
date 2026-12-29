module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Partner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.History.Definition
import Mathlib.Tactic.Linarith

/-! The actual history has the same signed disk cut as the two
comparison wings in a ball at the contact. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart

variable {p N t u R r : ℝ} {j : End} {w : ℂ}

theorem inner_track (R r u : ℝ) (w : ℂ) :
    w ∈ trail .inner R r u ↔ track (R+r) r u w.re (R - w.im) := by
  simp only [trail,mem_ofPred_eq,track]
  exact exists_congr fun v => and_congr_right fun _ => by
    rw [show w.im - (R - (R+r)*cos v) = -(R-w.im-(R+r)*cos v) by ring,neg_sq]

theorem outer_track (R r u : ℝ) (w : ℂ) :
    w ∈ trail .outer R r u ↔ track (R+r) r u w.re (R+2*r+w.im) := by
  simp only [trail,mem_ofPred_eq,track]
  exact exists_congr fun v => and_congr_right fun _ => by
    rw [show w.im - ((R+r)*cos v - (R+2*r)) = R+2*r+w.im-(R+r)*cos v by ring]

theorem trail_local (hN : 0 < N) (hr : N/5 ≤ r) (hR : N/5 ≤ R)
    (hu : u ∈ Ioc 0 (π/2)) (hw : ‖w‖ ≤ (1/10)*N) (hx : ‖w‖ ≤ (u/10)*N)
    (j : End) : w ∈ trail j R r u ↔ w ∈ localSet r (partner j R r) := by
  have hr' : 0 < r := by linarith only [hr,hN]
  have hR' : 0 < R := by linarith only [hR,hN]
  have hd : 0 < R+r := add_pos hR' hr'
  have hy := abs_le.mp ((Complex.abs_im_le_norm _).trans hw)
  have hbound : N/10 ≤ R - w.im := by linarith only [hy.2,hR]
  have hbound' : N/10 ≤ R+2*r+w.im := by linarith only [hy.1,hR,hr']
  have hh : ∀ y : ℝ, N/10 ≤ y → w.re/y ≤ u := by
    intro y h
    rw [div_le_iff₀ (by linarith only [h,hN] : 0 < y)]
    exact ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hx)).trans
      (by linarith only [mul_le_mul_of_nonneg_left h hu.1.le])
  have h₁ : 0 < R-w.im := by linarith only [hbound,hN]
  have h₂ : 0 < R+2*r+w.im := by linarith only [hbound',hN]
  have he : r ≤ R+r := le_add_of_nonneg_left hR'.le
  change w ∈ trail j R r u ↔ if w.re ≤ 0 then piece r w else piece (partner j R r) w
  split
  · rename_i h
    rw [disk_iff hr']
    cases j with
    | inner =>
      rw [inner_track,before hd (Ioc_subset_Icc_self hu) h h₁]
      constructor <;> intro h' <;> linarith only [h']
    | outer =>
      rw [outer_track,before hd (Ioc_subset_Icc_self hu) h h₂]
      constructor <;> intro h' <;> linarith only [h']
  rename_i h
  have h₀ := not_le.mp h
  cases j with
  | inner =>
    rw [inner_track,closest hd hr' he (hh _ hbound) h₀ h₁,partner,outside_iff hR']
    have hb : w.re^2 + (R-w.im)^2 < (R+r+r)^2 := by
      have hc : w.re^2 ≤ (r/2)^2 := by
        rw [← sq_abs w.re]
        exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans
          (by linarith only [hw,hr])) _
      have hd' := pow_le_pow_left₀ h₁.le
        (show R-w.im ≤ R+r/2 by linarith only [hy.1,hr]) 2
      linarith only [hc,hd',mul_pos hR' hr',sq_pos_of_pos hr']
    rw [and_iff_left hb]
    constructor <;> intro h' <;> linarith only [h']
  | outer =>
    rw [outer_track,closest hd hr' he (hh _ hbound') h₀ h₂,partner,
      disk_iff (show 0 < R+2*r by positivity)]
    have hb : (R+r-r)^2 < w.re^2 + (R+2*r+w.im)^2 := by
      rw [add_sub_cancel_right]
      exact (sq_lt_sq₀ hR'.le h₂.le).mpr (by linarith only [hy.1,hr,hN]) |>.trans_le
        (le_add_of_nonneg_left (sq_nonneg _))
    rw [and_iff_right hb]
    constructor <;> intro h' <;> linarith only [h']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
