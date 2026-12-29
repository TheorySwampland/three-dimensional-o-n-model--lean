module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Chamber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Side
import Mathlib.Tactic.Linarith

/-! Both wall displacements and both floor changes for a single doubling.
A reflection restores the lower orientation on the second buffer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

open scoped ComplexConjugate
variable {S : Finset Sweep.Site → ℝ} {A X : Set ℂ} {f : ℝ → ℝ}
    {m : Form} {K τ w L q ε C D α : ℝ} {c : ℂ}

def loss (K τ q ε C D α : ℝ) :=
  2*(C*ε^α) + (256*q + 16*(q/(ε/200)))*(D*(1/(inset K τ*ε))^2)

namespace Gauge

variable (h : Gauge m K τ w L q ε c f X)
include h

theorem half (hs : Submodular S) (he : ExteriorMonotone S) (ht : TranslationInvariant S)
    (hf : Inner.FlipInvariant S) (hd : Allowance S D) (hD : 0 ≤ D)
    (hp : TipAt S m K τ C α ε) (ha : Cut f A) :
    gain S X (box c w (2*L) ∩ A) - gain S X (box c (2*w) (2*(2*L)) ∩ A) ≤
      loss K τ q ε C D α := by
  have hw : 0 < w := by linarith only [h.frame.width,h.gap]
  rw [h.chamber_eq ha S w (by linarith only [h.pos]),
    h.chamber_eq ha S (2*w) (by linarith only [h.pos])]
  have h₁ := h.floor hs ht hf hd hD ha (r := w) (b := 2*L) (b' := 3*L)
    le_rfl (by linarith only [hw]) le_rfl (by linarith only [h.pos]) (by linarith only [h.pos])
  have h₂ := h.flank hs he ht hf hd hD hp ha (l := -w) (r := w) (a := -(2*w)) (b := w)
    (x := c.re-w) (W := 2*w) (.inl rfl)
    (fun u => by rw [one_mul]; constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b])
    (fun u => by rw [one_mul]; constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b])
    (by linarith only [h.frame.length,h.pos]) h.left

  have h₃ := h.flank hs he ht hf hd hD hp ha (l := -(2*w)) (r := w)
    (a := -(2*w)) (b := 2*w) (x := c.re+w) (W := 3*w) (.inr rfl)
    (fun u => by rw [neg_one_mul]; constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b])
    (fun u => by rw [neg_one_mul]; constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b])
    (by linarith only [h.frame.length,h.pos]) h.right
  have h₄ := h.floor hs ht hf hd hD ha (r := 2*w) (b := 3*L) (b' := 2*(2*L))
    (by linarith only [hw]) le_rfl (by linarith only [h.pos]) (by linarith only [h.pos])
    (by linarith only [h.pos])
  have hscale : L/(inset K τ*ε*L) = 1/(inset K τ*ε) := by
    rw [div_mul_eq_div_div_swap,div_self h.pos.ne']
  rw [hscale] at h₁ h₂ h₃ h₄
  unfold loss
  linarith only [h₁,h₂,h₃,h₄]

omit h in
private theorem backwards (ht : TranslationInvariant S) (hf : Inner.FlipInvariant S)
    (hx : Sweep.Window X) (ha : MeasurableSet A) (c : ℂ) (r d : ℝ) :
    gain S X (box c r d \ A) = gain S (Complex.conjLIE ⁻¹' X)
      (box (conj c) r d ∩ (Complex.conjLIE ⁻¹' Aᶜ)) := by
  have hh : Pose Complex.conjLIE := .reversed ⟨0,1,fun z => by simp⟩
  rw [← hh.gain ht hf hx (outside (window_box ..) ha)]
  congr 1
  ext z
  simp [box,abs_sub_comm,add_comm]

theorem full (hs : Submodular S) (he : ExteriorMonotone S) (ht : TranslationInvariant S)
    (hf : Inner.FlipInvariant S) (hd : Allowance S D) (hD : 0 ≤ D)
    (hp : TipAt S m K τ C α ε) (ha : Cut f A) :
    fee S (box c w (2*L)) X A - fee S (box c (2*w) (2*(2*L))) X A ≤
      2*loss K τ q ε C D α := by
  have hb : Cut (fun x => -(f x)) (Complex.conjLIE ⁻¹' Aᶜ) := by
    refine ⟨ha.measurable.compl.preimage Complex.conjLIE.continuous.measurable,?_,?_⟩
    · intro z hz hm
      have hh := ha.above (conj z) hm
      rw [Complex.conj_re,Complex.conj_im] at hh
      linarith only [hh,hz]
    intro z hz
    apply le_of_not_gt
    intro hg
    apply hz
    refine ha.below (conj z) ?_
    rw [Complex.conj_re,Complex.conj_im]
    linarith only [hg]
  rw [fee,fee,backwards ht hf h.test.window ha.measurable,
    backwards ht hf h.test.window ha.measurable]
  linarith only [h.half hs he ht hf hd hD hp ha,h.flip.half hs he ht hf hd hD hp hb]

end Gauge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
