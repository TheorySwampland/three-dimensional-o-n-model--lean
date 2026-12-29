module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Clearance

import Mathlib.Tactic.Linarith

/-! Separate an active face and its two ports from the remote region.
Near a moving wall only the left port uses the height of the shoulder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump

variable {s L W t y : ℝ} {A C T : Set ℂ}

theorem BaseClear.away (h : BaseClear s L W A C T) {x z : ℂ}
    (hx : -(7*L/4) - s/8 ≤ x.im) (hz : z ∈ T) : s/8 ≤ ‖x-z‖ := by
  refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm (x-z)))
  rw [Complex.sub_im]
  linarith only [hx,h.pos,h.small,h.deep _ hz]

theorem WallClear.away (h : WallClear s L W t y A C T) {x z : ℂ}
    (hx : 0 ≤ x.re)
    (hh : x.re ≤ 2*s → y-t/2-s/8 ≤ x.im ∧ x.im ≤ y+t/4)
    (hz : z ∈ T) : s/8 ≤ ‖x-z‖ := by
  by_contra! hc
  have hr := abs_lt.mp ((Complex.abs_re_le_norm (x-z)).trans_lt hc)
  have hi := abs_lt.mp ((Complex.abs_im_le_norm (x-z)).trans_lt hc)
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im] at hi
  obtain ⟨ha,hb⟩ := h.far _ hz
  have hw := hh (by linarith only [hr.2,ha,h.pos])
  rcases hb with he | he
  · rw [abs_of_nonpos ha] at he
    linarith only [hx,he,hr.2,h.short,h.pos]
  apply (not_lt_of_ge he)
  rw [abs_lt]
  constructor <;> linarith only [hi.1,hi.2,hw.1,hw.2,h.short,h.pos]

theorem WallClear.clear (h : WallClear s L W t y A C T) (x : ℂ) (hx : x ∈ A ∪ C)
    (hf : -(s/8) ≤ face s (y-t/2) (-(7*L/4)) x) (z : ℂ) (hz : z ∈ T) :
    s/8 ≤ ‖x-z‖ := by
  have hm := (le_max_iff.mp (le_min_iff.mp hf).2)
  rcases hm with hm | hm
  · have hr := (le_abs_self _).trans (Complex.abs_re_le_norm (x-z))
    rw [Complex.sub_re] at hr
    linarith only [hr,hm,(h.far _ hz).1,h.pos]
  exact h.away (h.box _ hx).1.le (fun hl => ⟨by linarith only [hm],h.low _ hx hl⟩) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
