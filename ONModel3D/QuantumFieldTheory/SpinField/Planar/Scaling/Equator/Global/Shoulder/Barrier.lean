module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Barrier.Distance

import Mathlib.Tactic.Linarith

/-! The bottom and wall clearances realize the same cut. The bottom
uses equal heights and the wall drops after its short first segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump

variable {s L W t y : ℝ} {A C T : Set ℂ}

private theorem extent {z : ℂ} (hw : W ≤ 6*L) (hz : 0 < z.re ∧ z.re < W ∧ |z.im| ≤ 8*L) :
    ‖z‖ ≤ 100*L := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_pos hz.1]
  linarith only [hw,hz.1,hz.2.1,hz.2.2]

private theorem straight (s L : ℝ) (z : ℂ) :
    face s (-(7*L/4)) (-(7*L/4)) z = z.im - -(7*L/4) :=
  min_eq_left (le_max_right ..)

theorem BaseClear.ramp (h : BaseClear s L W A C T) :
    Ramp s L W (-(7*L/4)) (-(7*L/4)) A C T := by
  refine ⟨h.pos,h.width,le_rfl,fun z hz => extent h.length (h.box _ hz),
    fun z hz => ⟨(h.box z hz).1,(h.box z hz).2.1⟩,?_,?_,?_,?_,h.ac,h.tc⟩
  · intro z hz
    rw [straight]
    linarith only [h.high z hz,h.pos,h.small]
  · intro z hx hx' hf
    rw [straight] at hf
    obtain ⟨h₁,h₂⟩ := abs_le.mp hf
    exact h.core z hx hx' (by linarith only [h₁,h.pos,h.small])
      (by linarith only [h₂,h.pos,h.small])
  · intro x _ hf z hz
    rw [straight] at hf
    exact h.away (by linarith only [hf]) hz
  intro z hz
  rw [norm_sub_rev,norm_sub_rev _ (⟨W,-(7*L/4)⟩ : ℂ)]
  exact ⟨h.away (by change -(7*L/4)-s/8 ≤ -(7*L/4); linarith [h.pos]) hz,
    h.away (by change -(7*L/4)-s/8 ≤ -(7*L/4); linarith [h.pos]) hz⟩

theorem WallClear.ramp (h : WallClear s L W t y A C T) :
    Ramp s L W (y-t/2) (-(7*L/4)) A C T := by
  have hy := (abs_le.mp h.height).1
  have hs := h.pos
  have ht := h.short
  have hu := h.small
  refine ⟨hs,h.width,by linarith only [hy,hs,ht,hu],fun z hz => extent h.length (h.box _ hz),
    fun z hz => ⟨(h.box z hz).1,(h.box z hz).2.1⟩,?_,?_,h.clear,?_,h.ac,h.tc⟩
  · intro z hz
    refine le_min (by linarith only [h.high _ hz,hs,ht,hu]) ?_
    by_cases he : z.re ≤ 2*s
    · exact le_max_of_le_right (by linarith only [h.tip _ hz he,ht,hs])
    exact le_max_of_le_left (by linarith only [he,hs])
  · intro z hx hx' hf
    obtain ⟨hl,hr⟩ := abs_le.mp hf
    refine h.core z hx hx' (by linarith only [(le_min_iff.mp hl).1,hs,ht,hu]) ?_
    rcases min_le_iff.mp hr with hh | hh
    · exact Or.inl (by linarith only [hh,hs,ht,hu])
    exact Or.inr ⟨by linarith only [(max_le_iff.mp hh).1,hs],
      by linarith only [(max_le_iff.mp hh).2,hs,ht]⟩
  intro z hz
  rw [norm_sub_rev,norm_sub_rev _ (⟨W,-(7*L/4)⟩ : ℂ)]
  constructor
  · refine h.away (show 0 ≤ (⟨0,y-t/2⟩:ℂ).re from le_rfl) ?_ hz
    intro _
    change _ ≤ y-t/2 ∧ y-t/2 ≤ _
    constructor <;> linarith only [hs,ht]
  refine h.away (show 0 ≤ W by linarith only [h.width,hs]) ?_ hz
  intro hw
  change W ≤ 2*s at hw
  linarith only [hw,h.width,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
