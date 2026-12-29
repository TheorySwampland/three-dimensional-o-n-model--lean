module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Chord
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reflection and translation of the local graph preserve both the
affine and curved shoulder bounds, including their orientation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump

namespace Regular

variable {m : Form} {K L d x : ℝ} {f : ℝ → ℝ}

theorem plus (h : Regular m K L d f x) (b : ℝ) : Regular m K L d (fun u => f u+b) x := by
  cases m with
  | affine =>
    obtain ⟨p,hp,he⟩ := h
    exact ⟨p,hp,fun t ht => by dsimp only; rw [he t ht]; ring⟩
  | curved =>
    obtain ⟨p,hp⟩ := h
    refine ⟨p,hp.slope,fun u hu v hv => ?_⟩
    rw [add_sub_add_right_eq_sub]
    exact hp.error u hu v hv

theorem neg (h : Regular m K L d f x) : Regular m K L d (fun u => -(f u)) x := by
  cases m with
  | affine =>
    obtain ⟨p,hp,he⟩ := h
    exact ⟨-p,by rwa [abs_neg],fun t ht => by dsimp only; rw [he t ht]; ring⟩
  | curved =>
    obtain ⟨p,hp⟩ := h
    refine ⟨fun t => -p t,fun t ht => (abs_neg _).trans_le (hp.slope t ht),?_⟩
    intro u hu v hv
    rw [show -f (x+v) - -f (x+u) - -p u*(v-u) =
      -(f (x+v) - f (x+u) - p u*(v-u)) by ring,abs_neg]
    exact hp.error u hu v hv

theorem left (h : Regular m K L d f x) : Regular m K L d (fun u => f (x+u)) 0 := by
  cases m <;> simpa only [Regular,zero_add,add_zero] using h

theorem right (h : Regular m K L d f x) : Regular m K L d (fun u => f (x-u)) 0 := by
  have hn {t : ℝ} (ht : t ∈ Icc (-d) d) : -t ∈ Icc (-d) d :=
    ⟨neg_le_neg ht.2,neg_le.mp ht.1⟩
  cases m with
  | affine =>
    obtain ⟨p,hp,he⟩ := h
    refine ⟨-p,by rwa [abs_neg],fun t ht => ?_⟩
    simpa only [sub_eq_add_neg,zero_add,neg_zero,add_zero,mul_neg,neg_mul] using he (-t) (hn ht)
  | curved =>
    obtain ⟨p,hp⟩ := h
    refine ⟨fun t => -p (-t),fun t ht => (abs_neg _).trans_le (hp.slope _ (hn ht)),?_⟩
    intro u hu v hv
    have he := hp.error _ (hn hu) _ (hn hv)
    rw [show -v- -u = -(v-u) by ring,mul_neg,neg_sq] at he
    simpa only [zero_add,sub_eq_add_neg,neg_mul] using he

theorem congr (h : Regular m K L d f x) {g : ℝ → ℝ} (hd : 0 ≤ d)
    (hg : ∀ u, |u-x| ≤ d → g u = f u) : Regular m K L d g x := by
  have he (t : ℝ) (ht : t ∈ Icc (-d) d) : g (x+t) = f (x+t) :=
    hg _ (by rw [add_sub_cancel_left]; exact abs_le.mpr ht)
  cases m with
  | affine =>
    obtain ⟨p,hp,ha⟩ := h
    exact ⟨p,hp,fun t ht => by rw [he t ht,hg x (by simpa using hd),ha t ht]⟩
  | curved =>
    obtain ⟨p,hp⟩ := h
    refine ⟨p,hp.slope,fun u hu v hv => ?_⟩
    rw [he u hu,he v hv]
    exact hp.error u hu v hv

theorem flat (m : Form) {K L d : ℝ} (hk : 0 ≤ K) (hl : 0 < L) (x y : ℝ) :
    Regular m K L d (fun _ => y) x := by
  cases m with
  | affine => exact ⟨0,by rwa [abs_zero],fun _ _ => by simp⟩
  | curved =>
    refine ⟨fun _ => 0,fun _ _ => by rwa [abs_zero],fun u _ v _ => ?_⟩
    rw [sub_self,zero_mul,sub_zero,abs_zero]
    positivity

theorem lipschitz (h : Regular m K L d f x) (hK : 0 ≤ K) (hL : 0 < L) (hd : d ≤ L)
    {z : ℝ} (hz : |z-x| ≤ d) : |f z-f x| ≤ 3*K*|z-x| := by
  have hu : z-x ∈ Icc (-d) d := abs_le.mp hz
  cases m with
  | affine =>
    obtain ⟨p,hp,he⟩ := h
    have hh := he (z-x) hu
    rw [add_sub_cancel] at hh
    rw [hh,add_sub_cancel_left,abs_mul]
    exact mul_le_mul_of_nonneg_right (hp.trans (by linarith only [hK])) (abs_nonneg _)
  | curved =>
    obtain ⟨p,hp⟩ := h
    have hh := hp.lipschitz hK hu (show (0:ℝ) ∈ Icc (-d) d from
      ⟨neg_nonpos.mpr ((abs_nonneg _).trans hz),(abs_nonneg _).trans hz⟩) hL hd
    simpa only [add_sub_cancel,add_zero,sub_zero] using hh

end Regular
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
