module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Contact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single moving point controls the physical diameter of the short crescent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric Biarc Filter
open Latitude (widths belt)
open scoped Pointwise RealInnerProductSpace Topology

variable {a r u θ s b v d : ℝ} {w z : ℂ} {x : Space}

def anchor (r : ℝ) := land (cos r) 0 (sin r)

theorem anchor_stereo (hr : r ∈ widths) : stereo (anchor r) = reference r := by
  have hh : 0 < 1+cos r := by linarith only [(band hr).cos_range.1]
  obtain ⟨h₁,h₂,h₃⟩ := landed (v := 0) (t := sin r) hh
    (by linarith only [sin_sq_add_cos_sq r])
  exact space_ext h₁ h₂ h₃

theorem anchor_bound (hr : r ∈ widths) : ‖anchor r‖ ≤ 1 := by
  have h : ‖anchor r‖ = 2*sin r/(1+cos r) := by
    have hh := (band hr).sin_range.1
    have hc := (band hr).cos_range.1
    rw [← sq_eq_sq₀ (norm_nonneg _) (div_nonneg (by linarith only [hh]) (by linarith only [hc])),
      Complex.sq_norm,Complex.normSq_apply]
    simp [anchor,land,sq]
  rw [h,div_le_one (by linarith only [(band hr).cos_range.1])]
  linarith only [(band hr).sin_range.2,(band hr).cos_range.1]

theorem anchor_motion (hr : r ∈ widths) (hs : s ∈ widths) :
    dist (anchor r) (anchor s) ≤ 4*|r-s| := by
  have hu : ‖reference r-reference s‖ ≤ 2*|r-s| := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),← real_inner_self_eq_norm_sq,
      dot,Matrix.vec3_dotProduct]
    change (cos r-cos s)*(cos r-cos s) + ((0:ℝ)-0)*(0-0) +
      (sin r-sin s)*(sin r-sin s) ≤ _
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (abs_cos_sub_cos_le r s) 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_sub_sin_le r s) 2
    rw [sq_abs] at h₁ h₂
    linarith only [h₁,h₂,sq_nonneg |r-s|]

  rw [dist_eq_norm]
  have h := Strong.Chord.expand (anchor_bound hr) (anchor_bound hs)
  rw [anchor_stereo hr,anchor_stereo hs] at h
  linarith only [h,hu]

theorem close (ha : Small a) (hr : r ∈ widths) (hw : w ∈ left a r \ right a r) :
    w ∈ closedBall (anchor r) (100*a) := by
  have hd : ‖w‖ ≤ 1 := (confined (lowerPlane ha hr) hw.1).le.trans (by norm_num)
  have hh := Strong.Chord.expand hd (anchor_bound hr)
  rw [anchor_stereo hr] at hh
  rw [mem_closedBall,dist_eq_norm]
  linarith only [hh,short ha hr hw,ha.1]

theorem later (ha : Small a) (hr : r ∈ widths) (hs : s ∈ widths) (he : r+100*a^2 < s) :
    wide a r ⊆ right a s ∧ left a r ⊆ base a s := by
  have ht : r < s := by linarith only [he,sq_nonneg a]
  have h₁ := lowerPlane ha hr
  have h₂ := lowerPlane ha hs
  have h₃ := upperPlane ha hr
  have h₄ := upperPlane ha hs
  have h (z : ℂ) (hz : z ∈ wide a r) : z ∈ right a s := by
    apply (mem_mark h₄).mpr
    have hc := mark_growth h₃ h₄ (by ring) ht (stereo_unit z)
    by_cases hd : z ∈ right a r
    · linarith only [hc,(mem_mark h₃).mp hd,ht]
    have hu := near_plane h₃ (show z ∈ left a r \ right a r from ⟨Or.resolve_right hz hd,hd⟩)
    linarith only [hc,(abs_le.mp hu).1,he,sq_nonneg a]
  refine ⟨fun _ => h _,?_⟩
  intro z hz
  refine ⟨(mem_mark h₂).mpr ?_,.inl (h z (.inl hz))⟩
  linarith only [mark_growth h₁ h₂ (by ring) ht (stereo_unit z),(mem_mark h₁).mp hz,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
end
