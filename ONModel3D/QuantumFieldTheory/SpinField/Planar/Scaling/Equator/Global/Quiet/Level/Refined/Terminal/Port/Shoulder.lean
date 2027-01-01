module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Regions
import Mathlib.Tactic.Linarith

/-! Realize the exact two-frame shoulder with the prescribed signed endpoint profile. -/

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

theorem shoulder (hw : w ∈ tiny) (hr : r ∈ widths) (hj : j^2 = 1)
    (hv : Visible d) (h : Span d a u w)
    (hf : Fits e d s a u r w F) (he : Fits e d s a u r w E) :
    ∃ f g : Frame, Shoulder K w length (sign e (Tip.bend r)) (sign e (Tip.bend r))
      (anchor d s j r) (face e F E) (face e E F) f g := by
  obtain ⟨t,ht,hp,hq⟩ := h.crossing hw hj hr s
  obtain ⟨f,g,hb,hk,h₁,h₂,h₃⟩ := Bow.Shoulder.frames hr e _ (axis_norm t s)
    hp hq (h.gap hw.1 s) hw.1 (hw.2.trans (by norm_num))
  refine ⟨f,g,?_,?_,hk,?_,fun _ hz => central hw hr h hf he hk h₁ h₂ hz⟩
  · rw [hb]
    change -(2/3:ℝ) ≤ cos t
    linarith only [hv r hr j hj,(abs_le.mp ((abs_cos_sub_cos_le _ _).trans ht)).1,hw.2]
  · rw [hb,recover hv hj hr,norm_sub_rev]
    exact ((chord_le ..).trans ht).trans (by unfold K; linarith only [hw.1])
  intro y hy hu
  rw [hb] at hy hu
  have ho := outside hw hr hj ht (stereo_unit y) hy hu
  have h₄ := signs hr ho hf he
  have h₅ := h₃ (stereo y) (stereo_unit y) hy.le
  rw [h₁,h₂] at h₅
  exact ⟨fun k => h₄.1 (h₅.1 k),fun k => h₄.2 (h₅.2 k)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
