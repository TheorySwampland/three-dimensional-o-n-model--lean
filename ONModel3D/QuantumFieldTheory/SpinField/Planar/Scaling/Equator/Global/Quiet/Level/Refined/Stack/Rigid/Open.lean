module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Rigid.Implementation
import Mathlib.Tactic.Linarith

/-! The action on open regions is open without a boundedness
assumption. For a bounded region extend the implementing chart to
a neighbourhood of its closure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Rigid

open Set Metric Real Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped ComplexConjugate RealInnerProductSpace


variable {Q : Orth} {A B : Set ℂ}

theorem act_mono (Q : Orth) (h : A ⊆ B) : act Q A ⊆ act Q B := by
  rintro z ⟨u,hu,he⟩
  exact ⟨u,h hu,he⟩

namespace Safe

variable (h : Safe Q A)
include h

theorem mono (hb : B ⊆ A) : Safe Q B := by
  obtain ⟨ε,hε,he⟩ := h
  exact ⟨ε,hε,fun z hz => he z (hb hz)⟩

theorem open_set (hp : IsOpen A) : IsOpen (act Q A) := by
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨w,hw,he⟩
  let B := A ∩ ball w 1
  have hb : B ⊆ A := inter_subset_left
  obtain ⟨f,hf⟩ := (h.mono hb).chart (isBounded_ball.subset inter_subset_right)
  refine ⟨act Q B,act_mono Q hb,?_,w,⟨hw,mem_ball_self one_pos⟩,he⟩
  rw [hf.image Subset.rfl]
  exact hf.opened _ Subset.rfl (hp.inter isOpen_ball)

theorem extend (hb : Bornology.IsBounded A) :
    ∃ V : Set ℂ, closure A ⊆ V ∧ IsOpen V ∧ Bornology.IsBounded V ∧ Safe Q V := by
  obtain ⟨ε,hε,he⟩ := h
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hb.closure
  let v (z : ℂ) := ⟪north,Q (stereo z)⟫
  have hv : Continuous v := continuous_const.inner (Q.continuous.comp stereo_continuous)
  have hl : closure A ⊆ {z | -1 + ε ≤ v z} :=
    closure_minimal (fun z hz => by simp only [mem_ofPred_eq,v,north_inner]; exact he _ hz)
      (isClosed_le continuous_const hv)
  refine ⟨ball 0 (R+1) ∩ {z | -1 + ε/2 < v z},?_,isOpen_ball.inter
    (isOpen_lt continuous_const hv),isBounded_ball.subset inter_subset_left,ε/2,half_pos hε,?_⟩
  · intro z hz
    exact ⟨mem_ball_zero_iff.mpr ((hR z hz).trans_lt (lt_add_one _)),
      lt_of_lt_of_le (by linarith only [hε] : -1+ε/2 < -1+ε) (hl hz)⟩
  intro z hz
  rw [← north_inner]
  exact le_of_lt hz.2

theorem compact_image (hb : Bornology.IsBounded A) :
    closure (act Q A) ⊆ act Q (closure A) := by
  obtain ⟨V,hv,_,hk,hr⟩ := h.extend hb
  obtain ⟨f,hf⟩ := hr.chart hk
  rw [hf.image (subset_closure.trans hv),hf.image hv]
  exact closure_minimal (image_mono subset_closure)
    (hb.isCompact_closure.image_of_continuousOn (hf.continuous.mono hv)).isClosed

end Safe
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Rigid
end
