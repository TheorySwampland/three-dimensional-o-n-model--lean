module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Reach.Definition
import Mathlib.Tactic.Linarith

/-! The previous strips are retained in the condition. Only the right
edge of the last strip is used in the next vertical cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Growth

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Reach

structure Cover (w r : ℝ) (P : Set ℂ) : Prop where
  window : Sweep.Window P
  span : w ≤ r
  inner : block w 0 (8*r) ⊆ P
  outer : P ⊆ block (8*r) 0 (8*r)
  edge : block (8*r) (4*r) (8*r) ⊆ P

variable {S : Finset Sweep.Site → ℝ} {w r : ℝ} {P X C T : Set ℂ}

theorem first (hw : 0 < w) : Cover w w (block (8*w) 0 (8*w)) := by
  refine ⟨window_block ..,le_rfl,?_,Subset.rfl,?_⟩
  · rintro z ⟨hz,hx,hy⟩
    exact ⟨hz,hx,by linarith only [hy,hw]⟩
  · rintro z ⟨hz,hx,hy⟩
    exact ⟨by linarith only [hz,hw],hx,hy⟩

theorem Cover.next (hw : 0 < w) (h : Cover w r P) :
    Cover w (2*r) (P ∪ block (16*r) (8*r) (16*r)) := by
  have hr := hw.trans_le h.span
  refine ⟨h.window.union (window_block ..), by linarith only [h.span,hr],?_,?_,?_⟩
  · rintro z ⟨hz,hx,hy⟩
    rcases lt_or_ge z.re (8*r) with h₁|h₁
    · exact Or.inl (h.inner ⟨hz,h₁,hy⟩)
    · exact Or.inr ⟨h₁,by linarith only [hx],by linarith only [hy,hr,h.span]⟩
  · rintro z (hz|⟨hz,hx,hy⟩)
    · obtain ⟨ha,hb,hc⟩ := h.outer hz
      exact ⟨ha,by linarith only [hb,hr],by linarith only [hc,hr]⟩
    · exact ⟨by linarith only [hz,hr],by linarith only [hx],by linarith only [hy]⟩
  · rintro z ⟨hz,hx,hy⟩
    exact Or.inr ⟨by linarith only [hz],by linarith only [hx],by linarith only [hy]⟩

theorem enlarge (hs : Submodular S) (hx : Sweep.Window X) (hc : Sweep.Window C)
    (ht : Sweep.Window T) (hp : Sweep.Window P) (h : X ⊆ P) (hd : Disjoint P T) :
    charge S X C T ≤ charge S P C T := by
  have he := chain_left S hx (hp.sdiff hx) hc ht
  rw [union_sdiff_cancel h] at he
  rw [he]
  exact le_add_of_nonneg_right (charge_nonneg hs (hp.sdiff hx) ht
    (hd.mono_left sdiff_subset))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Growth
end
