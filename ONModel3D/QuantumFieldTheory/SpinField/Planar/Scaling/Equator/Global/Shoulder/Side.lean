module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Gauge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Motion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two wall placements use opposite horizontal directions. The
reflected graph satisfies the same hypotheses for the upper reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump

open scoped ComplexConjugate

variable {m : Form} {K τ w L q ε : ℝ} {c : ℂ} {f : ℝ → ℝ} {X : Set ℂ}

namespace Gauge

variable (h : Gauge m K τ w L q ε c f X)
include h

private theorem arm {u j W : ℝ} (hj : j = 1 ∨ j = -1) (hw : 2*w ≤ W) (hu : W ≤ 3*w)
    (hl : Regular m K L (τ*L) (seen f u c.im j) 0)
    (hx : ∀ z ∈ place u c.im j ⁻¹' X, τ*L ≤ z.re ∧ z.re < W) :
    Wall m K τ (inset K τ*ε*L) L q W w ε (seen f u c.im j) (place u c.im j ⁻¹' X) := by
  let v := inset K τ*ε*L
  have hd : 100*(1+K)*v = τ*ε*L := by
    have hk := h.slope
    unfold v inset
    rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ (by positivity)]
  have hm : 100*v + 100*K*v ≤ 1/32*(ε*L) := by
    have he := mul_le_mul_of_nonneg_right h.ratio.2 (mul_pos h.step h.pos).le
    linarith only [he,hd]
  have hv : 0 < v := h.margin
  have hb : 0 ≤ K*v := mul_nonneg h.slope hv.le
  have hshort : 8*v ≤ ε*L := by linarith only [hm,hv,hb]
  have hw' : 0 < w := by linarith only [h.frame.width,h.gap]
  have hg (t : ℝ) : |seen f u c.im j t| ≤ L := h.cap _
  have hL := h.pos
  have ht := h.gap
  refine ⟨⟨⟨hL,h.thick.1,h.thick.2,by linarith only [hu,h.frame.length,hL],
    fun t => (hg t).trans (by linarith only [hL]),
    (place_pose u c.im hj).window h.test.window,?_⟩,hv,hshort,
    by linarith only [h.small,h.ratio.2],h.mesh,by linarith only [hw,h.length,h.frame.width,ht],
    hg 0,?_⟩,fun z hz => (hx z hz).1,h.ratio.2,h.small,by linarith only [hw,h.frame.width,ht],
    by linarith only [h.frame.width,ht],h.frame.length,hl⟩
  · intro z hz
    obtain ⟨hlo,hhi⟩ := hx z hz
    refine ⟨ht.trans_le hlo,hhi,?_⟩
    rw [seen,show z.im - (f (u+j*z.re)-c.im) = (place u c.im j z).im -
      f (place u c.im j z).re by dsimp [place]; ring]
    exact (h.test.thin _ hz).2
  intro x hx'
  have hs : τ*L ≤ L :=
    mul_le_of_le_one_left hL.le (h.ratio.2.trans (by norm_num))
  have hm' := mul_le_mul_of_nonneg_right h.small hL.le
  have hi := hl.lipschitz h.slope hL hs (z := x)
    (by rw [sub_zero,abs_of_nonneg hx'.1]; linarith only [hx'.2,hshort,hm',ht])
  rw [sub_zero,abs_of_nonneg hx'.1] at hi
  linarith only [hi,mul_le_mul_of_nonneg_left hx'.2 h.slope,hm,hv,hb]

theorem left :
    Wall m K τ (inset K τ*ε*L) L q (2*w) w ε (seen f (c.re-w) c.im 1)
      (place (c.re-w) c.im 1 ⁻¹' X) := by
  have hw : 0 < w := by linarith only [h.gap,h.frame.width]
  refine h.arm (.inl rfl) le_rfl (by linarith only [hw]) ?_ ?_
  · unfold seen
    simpa only [one_mul,sub_eq_add_neg] using h.frame.left.left.plus (-c.im)
  intro z hz
  have hh := abs_le.mp (h.test.thin (place (c.re-w) c.im 1 z) hz).1
  simp only [place,one_mul] at hh
  constructor <;> linarith only [h.gap,hh.1,hh.2]

theorem right :
    Wall m K τ (inset K τ*ε*L) L q (3*w) w ε (seen f (c.re+w) c.im (-1))
      (place (c.re+w) c.im (-1) ⁻¹' X) := by
  have hw : 0 < w := by linarith only [h.gap,h.frame.width]
  refine h.arm (.inr rfl) (by linarith only [hw]) le_rfl ?_ ?_
  · unfold seen
    simpa only [neg_one_mul,sub_eq_add_neg] using h.frame.right.right.plus (-c.im)
  intro z hz
  have hh := abs_le.mp (h.test.thin (place (c.re+w) c.im (-1) z) hz).1
  simp only [place,neg_one_mul] at hh
  constructor <;> linarith only [h.gap,hh.1,hh.2,hw]

theorem flip :
    Gauge m K τ w L q ε (conj c) (fun x => -(f x)) (Complex.conjLIE ⁻¹' X) := by
  have hb (x : ℝ) : |-f x - (conj c).im| ≤ L := by
    rw [Complex.conj_im,neg_sub_neg,abs_sub_comm]
    exact h.cap _
  refine ⟨⟨h.pos,h.frame.width,h.frame.length,fun x _ => hb x,h.frame.left.neg,h.frame.right.neg⟩,
    ⟨Flat.Pairing.reflected_window h.test.window,?_⟩,hb,h.slope,h.ratio,h.thick,h.mesh,h.small⟩
  intro z hz
  have hh := h.test.thin (conj z) hz
  simp only [Complex.conj_re,Complex.conj_im] at hh ⊢
  refine ⟨hh.1,?_⟩
  rw [show z.im - -f z.re = -(-z.im - f z.re) by ring,abs_neg]
  exact hh.2

end Gauge
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
