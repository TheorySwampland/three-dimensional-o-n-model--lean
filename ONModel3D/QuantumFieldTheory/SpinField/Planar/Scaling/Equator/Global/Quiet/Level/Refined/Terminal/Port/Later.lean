module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Data
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A radial advance absorbs the full quadratic defect even if only one of the two radii is exceptional. -/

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

open Loop.Ratio (radius)
variable {I : Set ℂ}

theorem decline (hr : r ∈ widths) (ht : t ∈ widths)
    (h : r+K*w^2 < t) :
    cos t + 32*w^2 < cos r := by
  unfold K at h
  have hi : 0 < t-r := by linarith only [h,sq_nonneg w]
  have hp : t-r ≤ 1 := by linarith only [hr.1,ht.2]
  have hu : (t-r)^3 ≤ t-r := pow_le_of_le_one hi.le hp (by norm_num)
  have hs : (t-r)/2 ≤ sin (t-r) := by
    linarith only [sin_ge_sub_cube hi.le,hi,hu]
  have he := cos_add r (t-r)
  rw [show r+(t-r)=t by ring] at he
  linarith only [he,h,hi,sq_nonneg w,mul_le_mul (Tip.radius_bounds hr).1 hs
    (by linarith only [hi]) (Latitude.widths_sin hr).le,
    mul_le_mul_of_nonneg_left (cos_le_one (t-r))
      (by linarith only [(Tip.radius_bounds hr).2.2] : 0 ≤ cos r)]

theorem shifted (h : Span d a u w) (hr : r ∈ widths) (ht : t ∈ widths)
    (hw : w ∈ tiny) (hh : r+K*w^2 < t)
    (hf : Fits e d s a u r w F) (he : Fits e d s a u t w E) : F ⊆ E := by
  intro z hz
  have hc := decline hr ht hh
  have hd : cos t + 16*w^2 < cos r - 16*w^2 := by linarith only [hc]
  have bound {v : ℝ} (hs : Shade d s v w (stereo z)) :
      |altitude a (s+u) (stereo z) - cos v| ≤ 16*w^2 ∧
      |altitude a (s-u) (stereo z) - cos v| ≤ 16*w^2 :=
    ⟨h.shaded hw.1 (stereo_unit _) hs,by
      rw [sub_eq_add_neg s u]
      exact h.opposite.shaded hw.1 (stereo_unit _) hs⟩
  let A := altitude a (s+u) (stereo z)
  let B := altitude a (s-u) (stereo z)
  let test (v : ℝ) := if e then v < A ∨ v < B else v < A ∧ v < B
  have mono {v y : ℝ} (hv : v ≤ y) (ht : test y) : test v := by
    unfold test at ht ⊢
    by_cases hE : e = true
    · rw [ite_eq_left hE] at ht ⊢
      exact ht.imp (hv.trans_lt ·) (hv.trans_lt ·)
    rw [ite_eq_right hE] at ht ⊢
    exact ⟨hv.trans_lt ht.1,hv.trans_lt ht.2⟩
  have pos : test (cos t + 16*w^2) := by
    by_cases hs : Shade d s r w (stereo z)
    · obtain ⟨hl,hu⟩ := bound hs
      have hA : cos t + 16*w^2 < A := hd.trans_le (by
        unfold A; linarith only [(abs_le.mp hl).1])
      have hB : cos t + 16*w^2 < B := hd.trans_le (by
        unfold B; linarith only [(abs_le.mp hu).1])
      unfold test
      split
      · exact .inl hA
      exact ⟨hA,hB⟩
    exact mono (show cos t + 16*w^2 ≤ cos r by linarith only [hc,sq_nonneg w])
      ((hf z hs).mp hz)
  by_cases hs : Shade d s t w (stereo z)
  · obtain ⟨hl,hu⟩ := bound hs
    have hA : A ≤ cos t + 16*w^2 := by unfold A; linarith only [(abs_le.mp hl).2]
    have hB : B ≤ cos t + 16*w^2 := by unfold B; linarith only [(abs_le.mp hu).2]
    unfold test at pos
    split at pos
    · exact (pos.elim hA.not_gt hB.not_gt).elim
    exact (hA.not_gt pos.1).elim
  exact (he z hs).mpr (mono (le_add_of_nonneg_right (by positivity)) pos)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
