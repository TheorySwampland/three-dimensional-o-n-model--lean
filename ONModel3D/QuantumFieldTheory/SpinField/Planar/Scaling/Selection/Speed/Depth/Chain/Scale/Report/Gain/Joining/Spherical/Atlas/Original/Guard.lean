module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Original.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! On a fixed compact box any positive loss in the width permits a
uniform truncation of the units. Only a bounded number of legs can
require the additional truncation at a fixed positive radius. -/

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

variable {τ A : ℝ}

theorem nearby (hτ : 1 < τ) :
    ∃ δ > (0:ℝ), ∀ x ∈ domain, ∀ y ∈ domain, dist x y < δ →
      speed s m i x ≤ τ * Real.sqrt (speed s m i x * speed s m i y) := by
  have hc := (isCompact_closedBall (0 : Point 2) (1/2)).uniformContinuousOn_of_continuous
    ((continuous_speed s m i).log fun x _ => (speed_pos s m i x).ne')
  obtain ⟨δ,hδ,hd⟩ := uniformContinuousOn_iff.mp hc (2 * Real.log τ)
    (mul_pos (by norm_num) (Real.log_pos hτ))
  refine ⟨δ,hδ, fun x hx y hy h => ?_⟩
  have hx' := speed_pos s m i x
  have hy' := speed_pos s m i y
  have ht := zero_lt_one.trans hτ
  have he := hd x hx y hy h
  rw [Real.dist_eq] at he
  have hv : speed s m i x < τ^2 * speed s m i y := by
    rw [← Real.log_lt_log_iff hx' (by positivity),Real.log_mul (by positivity) hy'.ne',
      Real.log_pow]
    norm_num
    linarith only [(abs_lt.mp he).2]
  rw [← sq_le_sq₀ hx'.le (by positivity),mul_pow,Real.sq_sqrt (mul_pos hx' hy').le,
    sq (speed s m i x),mul_left_comm (τ^2)]
  exact mul_le_mul_of_nonneg_left hv.le hx'.le

structure Guard (s : Resolution) (m : ℕ) (i : Fin (s.count m)) (τ A : ℝ) where
  threshold : ℝ
  pos : 0 < threshold
  upper : threshold ≤ 1
  paid : 1 < τ
  protect : 1 ≤ A
  margin : 0 < s.room m
  cut : ℝ
  radius : 0 < cut
  safe : ∀ x ∈ domain, A * (speed s m i x * threshold) ≤ min (s.room m / 2) (cut / 3)
  ratio : ∀ x ∈ domain, ∀ y ∈ domain, QFTInfra.Foundation.radius (center s m i x - center s m i y) < cut →
    speed s m i x ≤ τ * Real.sqrt (speed s m i x * speed s m i y)

theorem guard (hτ : 1 < τ) (hA : 1 ≤ A) : Nonempty (Guard s m i τ A) := by
  have hk : IsCompact domain := isCompact_closedBall _ _
  have hn : domain.Nonempty := ⟨0,mem_closedBall_self (by norm_num)⟩
  obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn hn (continuous_speed s m i)
  obtain ⟨y,hy,hmax⟩ := hk.exists_isMaxOn hn (continuous_speed s m i)
  obtain ⟨δ,hδ,hd⟩ := nearby s m i hτ
  let cut := speed s m i x * δ
  let D := min (s.room m / 2) (cut / 3)
  have hx' := speed_pos s m i x
  have hy' := speed_pos s m i y
  have hc : 0 < cut := mul_pos hx' hδ
  have hr := s.room_pos m
  have hp : 0 < A := zero_lt_one.trans_le hA
  let t := min 1 (D / (A * speed s m i y))
  have ht : 0 < t := by unfold t D; positivity
  refine ⟨⟨t,ht,min_le_left _ _,hτ,hA,hr,cut,hc,?_,?_⟩⟩
  · intro z hz
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmax hz) hp.le) ht.le).trans
      ((mul_comm _ _).le.trans ((le_div_iff₀ (mul_pos hp hy')).mp (min_le_right _ _)))
  intro z hz v hv h
  apply hd _ hz _ hv
  have hw : speed s m i x ≤ Real.sqrt (speed s m i z * speed s m i v) := by
    rw [Real.le_sqrt hx'.le (mul_pos (speed_pos ..) (speed_pos ..)).le,sq]
    exact mul_le_mul (hmin hz) (hmin hv) hx'.le (speed_pos ..).le
  rw [distance s m i hz hv] at h
  refine lt_of_mul_lt_mul_left ?_ hx'.le
  rw [dist_eq_norm]
  exact (mul_le_mul hw (Current.Multiple.norm_le_radius _) (norm_nonneg _) (Real.sqrt_nonneg _)).trans_lt h

end Original

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
