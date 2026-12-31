module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Screen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One horizontal readout at a front between two tangent supports.
The previous condition includes both the full floor and the roof
behind the front. The new condition differs from the clipped graph
only in the measured neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Set Real Metric Biarc
open scoped RealInnerProductSpace

namespace Tent

structure Slice (f : Frame) (α β x L : ℝ) (N U : Set ℂ) : Prop where
  floor : ∀ z ∈ window f x L, 0 < f.score β (stereo z) → z ∈ N
  roof : ∀ z ∈ window f x L, ⟪f.tangent,stereo z⟫ < x → 0 < f.score α (stereo z) → z ∈ N
  before : ∀ z ∈ U, z ∈ window f x L → ⟪f.tangent,stereo z⟫ ≤ x-L/50000 →
    0 < f.score α (stereo z)
  after : ∀ z ∈ U, z ∈ window f x L → x+L/50000 ≤ ⟪f.tangent,stereo z⟫ →
    0 < f.score β (stereo z)
  depth : ∀ z ∈ U, z ∈ window f x L → -(10^22*L^2) ≤ f.score β (stereo z)

variable {f : Frame} {α β x L : ℝ} {z : ℂ} {N U : Set ℂ}

theorem coordinate_bound (f : Frame) (x : ℝ) (y : Space) :
    ‖y-center f x‖ ≤ |1-⟪f.base,y⟫| + |⟪f.normal,y⟫| + |⟪f.tangent,y⟫-x| := by
  have hi := f.coordinates (y-center f x)
  rw [inner_sub_right,inner_sub_right,inner_sub_right,center_tangent,real_inner_self_eq_norm_sq] at hi
  simp only [
    center,inner_add_right,real_inner_smul_right,
    f.bb,f.bt,f.nb,f.nt,mul_zero,add_zero,sub_zero] at hi
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),center,← hi,add_sq,add_sq,sq_abs,sq_abs,sq_abs]
  linarith only [mul_nonneg (abs_nonneg (1-⟪f.base,y⟫)) (abs_nonneg ⟪f.normal,y⟫),
    mul_nonneg (abs_nonneg (1-⟪f.base,y⟫)) (abs_nonneg (⟪f.tangent,y⟫-x)),
    mul_nonneg (abs_nonneg ⟪f.normal,y⟫) (abs_nonneg (⟪f.tangent,y⟫-x))]

namespace Data

variable (h : Data f α β x L)
include h

theorem near_screen (hz : z ∈ window f x L) (hh : |⟪f.tangent,stereo z⟫-x| ≤ L/50000)
    (hu : f.score β (stereo z) ∈ Icc (-(10^22*L^2)) 0) :
    stereo z ∈ tube f α β x L := by
  have hp := h.length.1
  have hi := pow_le_pow_left₀ (norm_nonneg _) (h.near hz) 2
  have hv := hu.1
  have hw := hu.2
  rw [f.score_chord β (stereo_unit z)] at hv hw
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp h.floor).1 (sq_nonneg ‖stereo z-f.base‖)
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp h.floor).2 (sq_nonneg ‖stereo z-f.base‖)
  have hn : |⟪f.normal,stereo z⟫| ≤ 10^23*L^2 :=
    abs_le.mpr (by constructor <;> linarith only [hv,hw,h₁,h₂,hi,sq_nonneg L])
  refine ⟨mem_ball.mpr ?_,?_,?_⟩
  · rw [dist_eq_norm]
    refine (coordinate_bound f x (stereo z)).trans_lt ?_
    rw [chord f.norm_base (stereo_unit z),abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h.length.2 hp.le,hp,hn,hi,hh]
  · change |f.score β (stereo z)| < width L
    unfold width
    exact abs_lt.mpr (by constructor <;> linarith only [hu.1,hu.2,sq_pos_of_pos hp])
  change |f.score α (stereo z)| < width L
  unfold width
  refine abs_lt.mpr ⟨?_,?_⟩
  · linarith only [hu.1,(h.order (stereo_unit z)).2,sq_pos_of_pos hp]
  rw [f.score_chord α (stereo_unit z)]
  linarith only [(abs_le.mp hn).1,hi,sq_pos_of_pos hp,
    mul_le_mul_of_nonneg_right (abs_le.mp h.roof).2 (sq_nonneg ‖stereo z-f.base‖)]

theorem initial (hs : Slice f α β x L N U) :
    (stereo ⁻¹' (patch f α β x L).below) ∩ window f x L ⊆ N := by
  intro z hz
  rcases hz.1 with he|he
  · exact hs.floor z hz.2 he
  by_cases ht : ⟪f.tangent,stereo z⟫ < x
  · exact hs.roof z hz.2 ht he.1
  refine hs.floor z hz.2 ?_
  have hh : 0 < (right f x L).score (stereo z) := he.2.2
  rw [right_score] at hh
  linarith only [(h.order (stereo_unit z)).1,hh,le_of_not_gt ht,h.length.1]

theorem final (hs : Slice f α β x L N U) :
    (U ∩ window f x L) \ rim (patch f α β x L) ⊆
      ((stereo ⁻¹' (patch f α β x L).below) ∩ window f x L) ∪
        (stereo ⁻¹' screen f α β x L) := by
  intro z hz
  by_cases he : stereo z ∈ (patch f α β x L).below
  · exact .inl ⟨he,hz.1.2⟩
  have hn : f.score β (stereo z) ≤ 0 := le_of_not_gt (fun hb => he (.inl hb))
  have hd := hz.1.2
  have ht : |⟪f.tangent,stereo z⟫-x| ≤ L/50000 := by
    refine abs_le.mpr ⟨?_,?_⟩
    · by_contra! hu
      have hh := (near_coordinate f (stereo z) x).trans_lt
        (show ‖stereo z-center f x‖ < 2*L from hd)
      have hi := h.on_patch (stereo_unit z) (h.near hd)
        ⟨by linarith only [(abs_lt.mp hh).1,h.length.1],by linarith only [hu]⟩
      exact he (hi.1.mpr (hs.before z hz.1.1 hd (by linarith only [hu])))
    by_contra! hu
    exact hn.not_gt (hs.after z hz.1.1 hd (by linarith only [hu]))
  exact .inr ⟨missing hz.2 he,h.near_screen hd ht ⟨hs.depth z hz.1.1 hd,hn⟩⟩

end Data
end Tent

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
