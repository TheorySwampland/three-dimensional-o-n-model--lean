module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Room
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Place the single reading annulus eight powers above the previous mark. The prescribed dilation reserves the full closed buffer between the two open test balls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Chain.Scale.Report.Gain.Joining
open Precision.Circuit.Prune
open Network

variable {s L L₀ B : ℝ} {x : Point 2} {r : Spacing} {U : Set Volume.Space}

def gapSpacing (hs : 100 ≤ s) (h : 0 < L₀) : Spacing :=
  ⟨L₀*s^8,mul_pos h (pow_pos (by linarith only [hs]) _)⟩

theorem gap_room (hs : 100 ≤ s) (h : 0 < L₀) (hB : s^32 ≤ B) (x : Point 2) :
    let r := gapSpacing hs h
    let V' := Metric.ball (Volume.center x) (2*L₀)
    let W := (gapRing x r).shell s
    V' ⊆ Metric.ball (Volume.center x) (r.val/2) ∧ r.val ≤ L₀*B ∧
    Disjoint W V' ∧ W ∪ V' ⊆ Metric.ball (Volume.center x) (2*(L₀*B)) := by
  have hs₀ : 0 < s := by linarith only [hs]
  refine gap_space (r := gapSpacing hs h) hs (Metric.ball_subset_ball ?_) ?_
  · have hl : (2:ℝ) * 10^6 ≤ s^8 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hs 8)
    change 2*L₀ ≤ L₀*s^8 / 10^6
    linarith only [mul_le_mul_of_nonneg_left hl h.le]
  have hk : (10:ℝ)^7 ≤ s^22 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hs 22)
  calc
    10^7 * s^2 * (L₀*s^8) = L₀ * (10^7 * s^10) := by ring
    _ ≤ L₀ * (s^22 * s^10) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk (pow_pos hs₀ _).le) h.le
    _ ≤ L₀ * B := by
      rw [← pow_add]
      exact mul_le_mul_of_nonneg_left hB h.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
