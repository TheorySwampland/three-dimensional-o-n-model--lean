module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Tip
import Mathlib.Tactic.Linarith

/-! Each of the two nested comparisons that pay one endpoint
has a single moving exceptional ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip

open Set Metric Real
open Latitude (widths)
open Bow.Fan (Chart)
open Terminal (view)
open scoped Pointwise

structure Swipe (w : ℝ) (g : Chart) (X Y S U V : ℝ → Set ℂ) (p : ℝ → ℂ) : Prop where
  endpoint : End g p
  smaller : Fits w g X Y S U
  larger : Fits w g X Y S V
  subset : ∀ r ∈ widths, U r ⊆ V r
  change : ∀ r ∈ widths, ∀ x ∈ V r \ U r, dist x (p r) ≤ 3*w

variable {C θ β w l r : ℝ} {g : Chart} {X Y S U V : ℝ → Set ℂ} {p : ℝ → ℂ}

theorem Setup.change (e : Setup C θ β w l g X Y)
    (h : Swipe w g X Y S U V p) (hr : r ∈ widths) :
    view θ r (V r) \ view θ r (U r) ⊆ closedBall (tip θ p r) (C*w) := by
  rintro _ ⟨⟨x,hx,rfl⟩,hn⟩
  have hi := h.change r hr x ⟨hx,fun hu => hn ⟨x,hu,rfl⟩⟩
  exact mem_closedBall.mpr ((e.tip_close hr hi).trans (mul_le_mul_of_nonneg_right
    (by linarith only [e.cost]) e.tiny.1.le))

theorem Setup.motion (e : Setup C θ β w l g X Y)
    (hs : Original X Y S) (h : Swipe w g X Y S U V p) :
    Terminal.Motion 16 C θ w U V :=
  ⟨fun _ hr => ⟨e.rim h.smaller hr,e.rim h.larger hr⟩,
    fun r hr => ⟨h.subset r hr,e.inside hs h.larger hr⟩,
    fun _ hr _ hs' he => e.later hs h.smaller h.larger hr hs' he,
    tip θ p,e.tip_steady h.endpoint,fun _ hr => e.change h hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip
end
