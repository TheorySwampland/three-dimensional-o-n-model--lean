module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic.Polynomial
import Mathlib.Tactic.Linarith

/-! Blend a finite family of local approximants. The resulting
function agrees on a neighborhood of each grid point with its
own local approximant, including at the outside face of the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

def blend (a : Spacing) (M : ℕ) (Q : Site → Point 2 → ℝ) (p : Point 2) :=
  ∑ z ∈ box M, weight a z p * Q z p

variable {a : Spacing} {M : ℕ} {Q : Site → Point 2 → ℝ} {p : Point 2} {y : Site}

theorem smooth_blend (a : Spacing) (M : ℕ) (hQ : ∀ z, ContDiff ℝ ∞ (Q z)) :
    ContDiff ℝ ∞ (blend a M Q) :=
  ContDiff.sum fun z _ => (smooth_weight a z).mul (hQ z)

theorem blend_support (a : Spacing) (M : ℕ) (Q : Site → Point 2 → ℝ) :
    tsupport (blend a M Q) ⊆ Metric.closedBall 0 (a.val * (M+1:ℝ)) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro p hp
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! h
  apply hp
  refine sum_eq_zero fun z hz => ?_
  have he : weight a z p = 0 := by
    apply weight_zero
    have ht := norm_le_norm_sub_add p (point a z)
    rw [point_norm] at ht
    linarith only [h,ht,mul_le_mul_of_nonneg_left (mem_box_norm.mp hz) a.property.le,
      show 0 < a.val from a.property]
  rw [he,zero_mul]

theorem compact_blend (a : Spacing) (M : ℕ) (Q : Site → Point 2 → ℝ) :
    HasCompactSupport (blend a M Q) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (blend_support ..)

theorem blend_near (Q : Site → Point 2 → ℝ) (hy : y ∈ box M)
    (hp : ‖p - point a y‖ ≤ a.val/4) :
    blend a M Q p = Q y p := by
  rw [blend,sum_eq_single_of_mem y hy,weight_one hp,one_mul]
  exact fun z _ hz => by rw [weight_other hz hp,zero_mul]

theorem blend_local (a : Spacing) (Q : Site → Point 2 → ℝ) (hy : y ∈ box M) :
    blend a M Q =ᶠ[𝓝 (point a y)] Q y := by
  have ha : 0 < a.val := a.property
  filter_upwards [Metric.ball_mem_nhds (point a y) (by positivity : 0 < a.val/4)] with p hp
  rw [Metric.mem_ball,dist_eq_norm] at hp
  exact blend_near Q hy hp.le

theorem blend_eq {c : ℝ} (hp : ‖p‖ ≤ a.val * M)
    (hQ : ∀ z, weight a z p ≠ 0 → Q z p = c) :
    blend a M Q p = c := by
  calc
    blend a M Q p = ∑ z ∈ box M, weight a z p * c := by
      refine sum_congr rfl fun z _ => ?_
      by_cases hw : weight a z p = 0
      · rw [hw,zero_mul,zero_mul]
      rw [hQ z hw]
    _ = c := by rw [← sum_mul,partition hp,one_mul]

def extend (a : Spacing) (M : ℕ) (f : Site → ℝ) : RealTest :=
  (compact_blend a M (Ward.Cubic.poly a f)).toSchwartzMap
    (smooth_blend a M (Ward.Cubic.smooth a f))

theorem extend_apply (a : Spacing) (M : ℕ) (f : Site → ℝ) (p : Point 2) :
    extend a M f p = ∑ z ∈ box M, weight a z p * Ward.Cubic.poly a f z p := rfl

theorem extend_compact (a : Spacing) (M : ℕ) (f : Site → ℝ) :
    HasCompactSupport ⇑(extend a M f) := compact_blend ..

theorem extend_support (a : Spacing) (M : ℕ) (f : Site → ℝ) :
    tsupport ⇑(extend a M f) ⊆ Metric.closedBall 0 (a.val * (M+1:ℝ)) := blend_support ..

theorem extend_local (a : Spacing) (f : Site → ℝ) (hy : y ∈ box M) :
    ⇑(extend a M f) =ᶠ[𝓝 (point a y)] Ward.Cubic.poly a f y :=
  blend_local a _ hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end
