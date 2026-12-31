module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Reverse
import Mathlib.Tactic.Linarith

/-! Protect both poles of a full angular sweep. Reflection
interchanges the chips and keeps the remaining comparison fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Set Metric
open Strong.Opening (exterior exterior_open)
open Pivot (keep)
open scoped Topology

variable {z : ℂ} {R Y A W : Set ℂ} {s g t : ℝ}

def tips (s g : ℝ) := Pivot.cone s g ∪ (J ⁻¹' Pivot.cone s g)

theorem J_ne (hz : z ≠ 0) : J z ≠ 0 := fun h => hz (J_bijective.injective (h.trans J_zero.symm))

theorem J_continuous (hz : z ≠ 0) : ContinuousAt J z := by
  rw [show J = fun w => ((2:ℝ)^2) • Corner.flip w by
    funext w
    rw [J,Corner.circle,zero_add,sub_zero]]
  exact (Corner.continuousAt_flip hz).const_smul ((2:ℝ)^2)

theorem J_closure (hz : z ≠ 0) (ha : ∀ z, J z ∈ A ↔ z ∈ A) :
    J z ∈ closure A ↔ z ∈ closure A := by
  have h (y : ℂ) (hy : y ≠ 0) (hf : y ∈ closure A) : J y ∈ closure A :=
    (closure_mono (show J '' A ⊆ A from image_subset_iff.mpr fun x hx => (ha x).mpr hx))
      (mem_closure_image (J_continuous hy) hf)
  exact ⟨fun hh => J_twice z ▸ h _ (J_ne hz) hh,h _ hz⟩

theorem J_tips (s g : ℝ) (z : ℂ) : J z ∈ tips s g ↔ z ∈ tips s g := by
  rw [tips,mem_union,mem_preimage,J_twice,or_comm]
  rfl

theorem J_outside (hz : z ≠ 0) (hs : s ∈ Ioc (0:ℝ) (1/1000))
    (hd : z ∈ ball 0 (2*s)) : J z ∈ exterior (Pivot.cone s g) := by
  intro hm
  have ht : ‖J z‖ ≤ 2*s := mem_closedBall_zero_iff.mp
    (closure_ball_subset_closedBall (closure_mono inter_subset_left hm))
  rw [J_norm] at ht
  have hn : ‖z‖ < 1 := by linarith only [mem_ball_zero_iff.mp hd,hs.2]
  linarith only [(div_le_iff₀ (norm_pos_iff.mpr hz)).mp ht,
    mul_le_mul_of_nonneg_left hn.le hs.1.le,hs.2]

theorem tips_exterior (hz : z ≠ 0) (h : z ∈ exterior (Pivot.cone s g))
    (h' : J z ∈ exterior (Pivot.cone s g)) : z ∈ exterior (tips s g) := by
  rw [exterior,tips,closure_union,mem_compl_iff,mem_union]
  rintro (hh|hh)
  · exact h hh
  exact h' (closure_mono (image_preimage_subset _ _) (mem_closure_image (J_continuous hz) hh))

theorem keep_mono : keep R roof (tips s g) ⊆ keep R roof (Pivot.cone s g) :=
  inter_subset_inter_right _ (union_subset_union Subset.rfl
    (compl_subset_compl.mpr (closure_mono subset_union_left)))

theorem keep_near (hs : s ∈ Ioc (0:ℝ) (1/1000)) (hn : 0 ∉ R) :
    (J '' keep R roof (Pivot.cone s g)) ∩ ball 0 (2*s) = (J '' R) ∩ ball 0 (2*s) := by
  rw [J_image,J_image]
  refine Subset.antisymm (fun _ hz => ⟨hz.1.1,hz.2⟩) ?_
  intro z hz
  have hp : z ≠ 0 := by
    intro he
    have hh : J z ∈ R := hz.1
    rw [he,J_zero] at hh
    exact hn hh
  exact ⟨⟨hz.1,.inr (J_outside hp hs hz.2)⟩,hz.2⟩

theorem keep_far (hn : 0 ∉ R) :
    (J '' keep R roof (Pivot.cone s g)) \ closure (Pivot.cone s g) ⊆
      J '' keep R roof (tips s g) := by
  rw [J_image,J_image]
  intro z hz
  refine ⟨hz.1.1,?_⟩
  rcases hz.1.2 with h|h
  · exact .inl h
  have hp : J z ≠ 0 := fun he => hn (he ▸ (show J z ∈ R from hz.1.1))
  exact .inr (tips_exterior hp h (by rw [J_twice]; exact hz.2))

theorem reserve_fixed (hw : ∀ z, J z ∈ W ↔ z ∈ W) :
    J '' Pivot.reserve W bottom roof (tips s g) = Pivot.reserve W bottom roof (tips s g) := by
  rw [J_image]
  ext z
  by_cases hz : z = 0
  · rw [mem_preimage,hz,J_zero]
  simp only [Pivot.reserve,mem_preimage,mem_union,mem_inter_iff,mem_sdiff,exterior,
    mem_compl_iff,J_closure hz hw,J_closure hz J_roof,J_closure hz (J_tips _ _),J_bottom]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
