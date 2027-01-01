module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Anchor
import Mathlib.Tactic.Linarith

/-! Read the two endpoint tests away from the change and bound the signed discrepancy at a contact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Set Real Metric Biarc
open Tip (east northward altitude)
open Bow.Shoulder (axis axis_dot)
open Latitude (belt widths)
open scoped RealInnerProductSpace Pointwise

variable {w d s t a b c r u v θ j m q : ℝ} {x y : Space} {z p : ℂ}

variable {F E : Set ℂ} {e : Bool} {f g : Frame}

def amount (e : Bool) (r a v : ℝ) (y : Space) :=
  sign e ((altitude a v y-cos r)/sin r)

def model (e : Bool) (r a s u : ℝ) (y : Space) : Prop :=
  if e then cos r < altitude a (s+u) y ∨ cos r < altitude a (s-u) y
  else cos r < altitude a (s+u) y ∧ cos r < altitude a (s-u) y

def Fits (e : Bool) (d s a u r w : ℝ) (F : Set ℂ) : Prop :=
  ∀ z, ¬Shade d s r w (stereo z) → (z ∈ F ↔ model e r a s u (stereo z))

theorem signs (hr : r ∈ widths) (hs : ¬Shade d s r w (stereo z))
    (hf : Fits e d s a u r w F) (he : Fits e d s a u r w E) :
    (0 < amount e r a (s+u) (stereo z) ∨ 0 < amount e r a (s-u) (stereo z) →
      z ∈ face e F E) ∧
    (amount e r a (s+u) (stereo z) < 0 ∧ amount e r a (s-u) (stereo z) < 0 →
      z ∉ face e E F) := by
  have hp := Latitude.widths_sin hr
  cases e <;> simp only [face,ite_true,Bool.false_eq_true,ite_false,mem_compl_iff,not_not,
    hf z hs,he z hs,model,amount,sign,neg_pos,neg_lt_zero,div_pos_iff_of_pos_right hp,
    div_lt_iff₀ hp,zero_mul,sub_pos,sub_neg]
  · exact ⟨fun h h' => h.elim (fun i => i.not_gt h'.1) (fun i => i.not_gt h'.2),id⟩
  exact ⟨id,fun h h' => h'.elim h.1.not_gt h.2.not_gt⟩

theorem Span.score (h : Span d a u w) (hw : w ∈ tiny) (hr : r ∈ widths)
    (hs : Shade d s r w x) (hx : ‖x‖ = 1) (e : Bool) :
    |amount e r a (s+u) x| ≤ 40*w^2 := by
  have hm : |sign e ((altitude a (s+u) x-cos r)/sin r)| =
      |(altitude a (s+u) x-cos r)/sin r| := by cases e <;> simp [sign]
  rw [amount,hm,abs_div,abs_of_pos (Latitude.widths_sin hr),div_le_iff₀ (Latitude.widths_sin hr)]
  linarith only [h.shaded hw.1 hx hs,
    mul_le_mul_of_nonneg_right (Tip.radius_bounds hr).1 (sq_nonneg w)]

theorem score_gap (h : Bend f g b b 1000000000000 w) (hw : w ∈ tiny)
    (hx : ‖x‖ = 1) (hd : ‖x-f.base‖ ≤ 1000000000000*w) :
    |f.score b x - g.score b x| ≤ (1000000000000*w)^2 := by
  have hn : ‖g.normal-f.normal‖ ≤ 1000000000000*w := by
    rcases h.2 with hi|hi
    · rw [hi.1,sub_self,norm_zero]
      linarith only [hw.1]
    exact hi.2.2
  have ht := (abs_real_inner_le_norm (g.normal-f.normal) (x-f.base)).trans
    (mul_le_mul hn hd (norm_nonneg _) (by linarith only [hw.1]))
  have he : ⟪g.normal,f.base⟫ = 0 := by rw [← h.1,g.nb]
  rw [inner_sub_left,inner_sub_right,inner_sub_right,he,f.nb,sub_zero,sub_zero] at ht
  rw [Frame.score_chord _ _ hx,Frame.score_chord _ _ hx,h.1,sub_sub_sub_cancel_left,pow_two]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
