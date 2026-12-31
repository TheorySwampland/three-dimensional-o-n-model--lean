module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Face
import Mathlib.Tactic.Linarith

/-! A single clipped endpoint is a permitted terminal cut.
The comparison uses the original shoulders outside the cut and the
common central barrier inside it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip

open Set Metric Real Biarc
open Latitude (widths)
open Bow.Fan (Chart)
open Terminal (view face sign profile)
open scoped Pointwise

variable {C θ β w l : ℝ} {g : Chart} {X Y S U V : ℝ → Set ℂ} {p : ℝ → ℂ}

theorem Setup.transfer (e : Setup C θ β w l g X Y)
    (hs : Original X Y S) (h : Swipe w g X Y S U V p)
    (he : Fan.Shoulder C θ w l p S g.disk) :
    Terminal.Cut 16 C θ w l U V := by
  obtain ⟨u,v,a,hu,hv,hg⟩ := he
  refine ⟨e.motion hs h,u,v,a,hu,hv,fun r hr => ?_⟩
  obtain ⟨f,b,hf,hclose,hb,ho,hc⟩ := hg r hr
  refine ⟨tip θ p r,f,b,e.change h hr,hf,?_,hb,?_,?_⟩
  · refine hclose.trans ?_
    linarith only [mul_le_mul_of_nonneg_right e.cost e.tiny.1.le,e.tiny.1]
  · intro y hn hl
    obtain ⟨hi,hj⟩ := ho y hn hl
    exact ⟨fun hh => (e.face_eq hr h.smaller h.larger a h.endpoint hclose hn hl).mpr (hi hh),
      fun hh hm => hj hh ((e.face_eq hr h.larger h.smaller a h.endpoint hclose hn hl).mp hm)⟩
  intro y hn
  obtain ⟨hi,hj⟩ := hc y hn
  exact ⟨fun hh => e.face_in hr h.smaller h.larger a (hi hh),
    fun hh hm => hj hh (e.face_out hr h.larger h.smaller a hm)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip
end
