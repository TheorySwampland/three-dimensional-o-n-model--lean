module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Scene
import Mathlib.Tactic.Linarith

/-! Restrict the allowed longitudes on both halves in the same
way. This covers both the full upper sweep and just its two ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Set Real
open Latitude (widths)

variable {θ d b u h C : ℝ} {X Y : ℝ → Set ℂ} {T : Set ℝ}

structure Steps (u : ℝ) (T : Set ℝ) : Prop where
  left : 0 ∈ T
  right : u ∈ T
  within : T ⊆ Icc 0 u

theorem band_add (b : ℝ) (hw : Steps u T) {v : ℝ} (hv : v ∈ T) :
    b+v ∈ band b u := by
  obtain ⟨hl,hu⟩ := hw.within hv
  exact ⟨by linarith only [hl,hu],by linarith only [hu]⟩

theorem band_sub (b : ℝ) (hw : Steps u T) {v : ℝ} (hv : v ∈ T) :
    b-v ∈ band b u := by
  obtain ⟨hl,hu⟩ := hw.within hv
  exact ⟨by linarith only [hu],by linarith only [hl,hu]⟩

theorem compare_neg {r v : ℝ} {x : ℂ} (hr : Data θ d r) (hv : v ∈ Icc 0 π)
    (hp : x ∈ cap (θ,r) d (b-v)) (hn : x ∉ cap (θ,r) d (b+v)) :
    across x b < 0 := by
  have ha : 0 < score θ d r x (b-v) := (hr.mem _).mp hp
  have hb : score θ d r x (b+v) ≤ 0 := le_of_not_gt fun hh => hn ((hr.mem _).mpr hh)
  have hi := sub_neg.mpr (hb.trans_lt ha)
  rw [reflected] at hi
  exact lt_of_not_ge fun ht => hi.not_ge (mul_nonneg
    (mul_nonneg (mul_pos (by norm_num) hr.offset_bounds.1).le ht)
      (sin_nonneg_of_nonneg_of_le_pi hv.1 hv.2))

theorem Scene.group (e : Scene θ d u h) (hc : 50000 ≤ C) (hw : Steps u T)
    (hx : Sheet X) (hy : Sheet Y)
    (ha : ∀ r ∈ widths, ∀ x, x ∈ X r ↔ ∃ v ∈ T, x ∈ cap (θ,r) d (b+v))
    (hb : ∀ r ∈ widths, ∀ x, x ∈ Y r ↔ ∃ v ∈ T, x ∈ cap (θ,r) d (b-v)) :
    Sweep C h X Y (convexChart θ d b u) := by
  refine sweep e.base e.turn e.positive hc (e.outer_guide b) ?_ ?_ ?_ ?_
  · refine e.outer (f := fun P => ∃ v ∈ T, P (b+v)) hx ?_ ha ?_ ?_
    · rintro P Q hq ⟨v,hv,hp⟩
      exact ⟨v,hv,hq _ (band_add b hw hv) hp⟩
    · rintro P ⟨v,hv,hp⟩
      exact ⟨_,band_add b hw hv,hp⟩
    rintro P (hp|hp)
    · exact ⟨0,hw.left,by rwa [add_zero]⟩
    exact ⟨_,hw.right,hp.2⟩
  · refine e.outer (f := fun P => ∃ v ∈ T, P (b-v)) hy ?_ hb ?_ ?_
    · rintro P Q hq ⟨v,hv,hp⟩
      exact ⟨v,hv,hq _ (band_sub b hw hv) hp⟩
    · rintro P ⟨v,hv,hp⟩
      exact ⟨_,band_sub b hw hv,hp⟩
    rintro P (hp|hp)
    · exact ⟨0,hw.left,by rwa [sub_zero]⟩
    exact ⟨_,hw.right,hp.1⟩
  · rintro r hr x ⟨hp,hn⟩
    obtain ⟨v,hv,hv'⟩ := (ha r hr x).mp hp
    exact (e.outer_side hr b x).mpr (compare (e.view hr)
      ⟨(hw.within hv).1,(hw.within hv).2.trans e.angle.2⟩ hv'
      (fun he => hn ((hb r hr x).mpr ⟨v,hv,he⟩)))
  rintro r hr x ⟨hp,hn⟩ hm
  obtain ⟨v,hv,hv'⟩ := (hb r hr x).mp hp
  exact (compare_neg (e.view hr) ⟨(hw.within hv).1,(hw.within hv).2.trans e.angle.2⟩
    hv' (fun he => hn ((ha r hr x).mpr ⟨v,hv,he⟩))).not_gt ((e.outer_side hr b x).mp hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
