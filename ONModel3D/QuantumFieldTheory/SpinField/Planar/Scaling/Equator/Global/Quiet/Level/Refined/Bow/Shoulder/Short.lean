module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Contact.Shift
import Mathlib.Tactic.Linarith

/-! In a small neighbourhood of either end of the notch,
the ordering of the two neighbouring scores is fixed by the
perpendicular coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Real Set Metric
open Latitude (widths)
open Bow.Fan (notch plus minus across)
open Bow.Contact (Panel Parts across_bound)

variable {θ d b t r β w l : ℝ}

theorem arm_size (h : Panel θ d (2*t) β w l) (hr : r ∈ widths) (v : ℝ) :
    4*l ≤ Fan.exit θ d b v r * sin t := by
  have ht := h.scene.half_turn
  have hs := Bow.sin_lower (show t ∈ Icc 0 (π/2) from ⟨ht.1.le,ht.2⟩)
  have he := (h.scene.view hr).ray_bounds b v
  linarith only [mul_le_mul he.1 hs (half_pos ht.1).le ((h.scene.view hr).exit_pos b v).le,
    h.visible,h.length]

theorem short_plus (h : Panel θ d (2*t) β w l) (b : ℝ) :
    Parts θ w l (notch θ d b t (plus θ d b t))
      (fun r => cap (θ,r) d b) (fun r => join (θ,r) d (b-2*t) (b+2*t)) := by
  have hk := Fan.plus_crossing h.scene.base h.scene.turn b t
  have hs := h.scene.outer_notch (le_refl 50000) b
  obtain ⟨ha,hb,hc,hd⟩ := corners h hs hk
  have ht : 2*t ∈ Icc 0 π := ⟨h.scene.angle.1.le,h.scene.angle.2⟩
  refine parts (fun r hr => ?_) (ha.four hb ?_) (hc.four hd ?_)
  · have he := h.plus_rim b (plus θ d b t) hr
    rw [mul_div_cancel_left₀ _ two_ne_zero] at he
    exact he
  · intro r hr x hx
    have he := (across_bound _ _ b : |across x b -
      across ((notch θ d b t (plus θ d b t)).start r) b| ≤ _).trans hx
    rw [Fan.start_across,plus] at he
    have hh : across x b ≤ 0 := by
      linarith only [(abs_le.mp he).2,arm_size (b := b) h hr (b+t)]
    exact ⟨Iff.rfl,fun hp => hp.elim id (fun hp => of_not_not fun hn =>
      hh.not_gt (Fan.compare (h.scene.view hr) ht hp hn)),Or.inl⟩
  intro r hr x hx
  have he := (across_bound _ _ b : |across x b -
    across ((notch θ d b t (plus θ d b t)).finish r) b| ≤ _).trans hx
  rw [Fan.finish_across,plus] at he
  have hh : 0 ≤ across x b := by
    linarith only [(abs_le.mp he).1,arm_size (b := b) h hr (b+t)]
  exact ⟨Iff.rfl,fun hp => hp.elim (fun hp => of_not_not fun hn =>
    hh.not_gt (Fan.compare_neg (h.scene.view hr) ht hp hn)) id,Or.inr⟩

theorem short_minus (h : Panel θ d (2*t) β w l) (b : ℝ) :
    Parts θ w l (notch θ d b t (minus θ d b t))
      (fun r => cap (θ,r) d (b-2*t) ∩ cap (θ,r) d (b+2*t)) (fun r => cap (θ,r) d b) := by
  have hk := Fan.minus_crossing h.scene.base h.scene.turn b t
  have hs := h.scene.inner_notch (le_refl 50000) b
  obtain ⟨ha,hb,hc,hd⟩ := corners h hs hk
  have ht : 2*t ∈ Icc 0 π := ⟨h.scene.angle.1.le,h.scene.angle.2⟩
  refine parts (fun r hr => ?_) (hb.four ha ?_) (hd.four hc ?_)
  · have he := h.minus_rim b (minus θ d b t) hr
    rw [mul_div_cancel_left₀ _ two_ne_zero] at he
    exact he
  · intro r hr x hx
    have he := (across_bound _ _ b : |across x b -
      across ((notch θ d b t (minus θ d b t)).start r) b| ≤ _).trans hx
    rw [Fan.start_across,minus] at he
    have hh : 0 ≤ across x b := by
      linarith only [(abs_le.mp he).1,arm_size (b := b) h hr (b+t+π)]
    exact ⟨⟨fun hp => hp.1,fun hp => ⟨hp,of_not_not fun hn =>
      hh.not_gt (Fan.compare_neg (h.scene.view hr) ht hp hn)⟩⟩,Iff.rfl⟩
  intro r hr x hx
  have he := (across_bound _ _ b : |across x b -
    across ((notch θ d b t (minus θ d b t)).finish r) b| ≤ _).trans hx
  rw [Fan.finish_across,minus] at he
  have hh : across x b ≤ 0 := by
    linarith only [(abs_le.mp he).2,arm_size (b := b) h hr (b+t+π)]
  exact ⟨⟨fun hp => hp.2,fun hp => ⟨of_not_not (fun hn =>
    hh.not_gt (Fan.compare (h.scene.view hr) ht hp hn)),hp⟩⟩,Iff.rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
