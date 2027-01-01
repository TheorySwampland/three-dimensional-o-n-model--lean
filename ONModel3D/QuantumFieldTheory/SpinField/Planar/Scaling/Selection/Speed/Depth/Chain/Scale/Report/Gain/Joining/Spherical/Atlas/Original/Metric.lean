module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Flip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The local unit on each microscopic box is positive and continuous.
Its geometric mean at two points gives the exact change in distances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Metric MeasureTheory Finset
open scoped Classical

namespace Original

open Column (windowRadius)
variable (s : Resolution) (m : ℕ) (i : Fin (s.count m))

def domain := closedBall (0 : Point 2) (1/2)

def center (x : Point 2) := change (s.normal m i) north (s.localAt m i x)
def speed (x : Point 2) := quotient (s.normal m i) (s.localAt m i x) * (s.pitch m windowRadius).val

theorem speed_pos (x : Point 2) : 0 < speed s m i x :=
  mul_pos (quotient_pos ..) (s.pitch m windowRadius).property

theorem orient (x : Point 2) : QFTInfra.Foundation.radius (s.oriented m i x) = QFTInfra.Foundation.radius x := by
  rw [Resolution.oriented]
  split
  · rfl
  rw [← sq_eq_sq₀ (show 0 ≤ QFTInfra.Foundation.radius (reflect x) from Real.sqrt_nonneg _)
    (show 0 ≤ QFTInfra.Foundation.radius x from Real.sqrt_nonneg _),radius_sq,radius_sq]
  simp [reflect]

theorem source {x : Point 2} (hx : x ∈ domain) : s.oriented m i x ∈ probeBall windowRadius := by
  change QFTInfra.Foundation.radius (s.oriented m i x) ≤ 1
  rw [orient]
  linarith only [Current.Multiple.radius_le_norm x,mem_closedBall_zero_iff.mp hx]

theorem safe {x : Point 2} (hx : x ∈ domain) : s.localAt m i x ∈ openDomain (s.normal m i) north :=
  s.local_safe m i windowRadius (source s m i hx)

theorem continuous_local : Continuous (s.localAt m i) := by
  have ho : Continuous (s.oriented m i) := by
    unfold Resolution.oriented
    by_cases hi : i ∈ s.side m
    · simp only [hi,ite_true]; exact continuous_id
    simp only [hi,ite_false]
    exact continuous_pi fun j => by unfold reflect; split <;> fun_prop
  exact ((continuous_const (y := (s.pitch m windowRadius).val)).smul ho).add
    (continuous_const (y := s.offset m i))

theorem continuous_center : ContinuousOn (center s m i) domain := by
  exact fun _ hx => ((change_diff (s.normal_unit m i) north_norm
    (safe s m i hx)).continuousAt.comp (continuous_local s m i).continuousAt).continuousWithinAt

theorem continuous_speed : ContinuousOn (speed s m i) domain := by
  exact ((unit_smooth.continuous.comp (continuous_local s m i)).continuousOn.div
    (unit_smooth.continuous.comp_continuousOn (continuous_center s m i))
    (fun _ _ => (unit_pos _).ne')).mul continuousOn_const

theorem distance {x y : Point 2} (hx : x ∈ domain) (hy : y ∈ domain) :
    QFTInfra.Foundation.radius (center s m i x - center s m i y) =
      Real.sqrt (speed s m i x * speed s m i y) * QFTInfra.Foundation.radius (x-y) := by
  have h := chart_dist north (center s m i x) (center s m i y)
  conv_lhs at h =>
    rw [center,center,chart_change (s.normal_unit m i) north_norm (safe s m i hx),
      chart_change (s.normal_unit m i) north_norm (safe s m i hy),chart_dist]
  have he : QFTInfra.Foundation.radius (s.localAt m i x - s.localAt m i y) =
      (s.pitch m windowRadius).val * QFTInfra.Foundation.radius (x-y) := by
    rw [Resolution.localAt,Resolution.localAt,Resolution.localPoint,Resolution.localPoint,
      add_sub_add_right_eq_sub,← smul_sub,Stress.Geometry.radius_smul (s.pitch m windowRadius).property.le]
    have hr : s.oriented m i x - s.oriented m i y = s.oriented m i (x-y) := by
      funext j
      by_cases hi : i ∈ s.side m <;> by_cases hj : j = 0 <;>
        simp [Resolution.oriented,reflect,hi,hj]
      ring
    rw [hr,orient]
  rw [he] at h
  have hu := unit_pos (center s m i x)
  have hv := unit_pos (center s m i y)
  have ht := (s.pitch m windowRadius).property
  refine mul_left_cancel₀ (Real.sqrt_pos.mpr (mul_pos hu hv)).ne' ?_
  rw [← h,← mul_assoc,← mul_assoc,← Real.sqrt_mul (mul_pos hu hv).le]
  conv_lhs => rw [← Real.sqrt_sq ht.le,← Real.sqrt_mul (mul_nonneg
    (unit_pos _).le (unit_pos _).le)]
  refine congrArg (· * QFTInfra.Foundation.radius (x-y)) (congrArg Real.sqrt ?_)
  unfold speed quotient center at *
  field_simp

end Original

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
