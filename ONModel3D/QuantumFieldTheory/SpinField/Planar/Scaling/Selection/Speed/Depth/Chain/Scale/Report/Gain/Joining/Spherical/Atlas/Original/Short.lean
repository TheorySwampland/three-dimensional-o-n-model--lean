module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Original.Guard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Apply the guard independently to the width of each leg. -/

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

theorem apart {j : Fin (s.count m)} (h : i ≠ j) {x y : Point 2}
    (hx : x ∈ domain) (hy : y ∈ domain) :
    s.room m < QFTInfra.Foundation.radius (center s m i x - center s m j y) := by
  have hu := s.local_dist m i windowRadius (source s m i hx)
  have hv := s.local_dist m j windowRadius (source s m j hy)
  let a := chart north (center s m i x)
  let b := chart north (center s m j y)
  have hl : dist a (s.center m i) < s.room m := by
    unfold a center
    rw [chart_change (s.normal_unit m i) north_norm (safe s m i hx)]
    exact hu
  have hr : dist b (s.center m j) < s.room m := by
    unfold b center
    rw [chart_change (s.normal_unit m j) north_norm (safe s m j hy)]
    exact hv
  have h₀ : gap (s.width m) / 8 ≤ dist (s.center m i) (s.center m j) :=
    Cell.separate _ _ ((number _).injective.ne h)
  have h₁ : s.room m < dist a b := by
    have hh := dist_triangle (s.center m i) a (s.center m j)
    rw [dist_comm _ a] at hh
    have hv' := dist_triangle a b (s.center m j)
    unfold Resolution.room at *
    linarith only [h₀,hh,hv',hl,hr,gap_pos (s.width_pos m)]
  refine h₁.trans_le ?_
  unfold a b
  rw [chart_dist]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr
    ((mul_le_of_le_one_right (unit_pos _).le (unit_le _)).trans (unit_le _)))

namespace Guard

variable {s m i} {τ A : ℝ} (g : Guard s m i τ A)

def factor (r : ℝ) := (if g.threshold < r then g.threshold else 1) / τ

theorem factor_pos (r : ℝ) : 0 < g.factor r := by
  refine div_pos ?_ (zero_lt_one.trans g.paid)
  split
  · exact g.pos
  exact one_pos

theorem factor_le (r : ℝ) : g.factor r ≤ 1 / τ := by
  refine div_le_div_of_nonneg_right ?_ (zero_lt_one.trans g.paid).le
  split
  · exact g.upper
  exact le_rfl

theorem shrink {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) : g.factor r * r ≤ g.threshold := by
  by_cases h : g.threshold < r
  · rw [factor,ite_eq_left h]
    exact (mul_le_of_le_one_right (div_pos g.pos (zero_lt_one.trans g.paid)).le hu).trans
      (div_le_self g.pos.le g.paid.le)
  exact (mul_le_of_le_one_left hr.le
    ((g.factor_le _).trans (div_le_self zero_le_one g.paid.le))).trans (le_of_not_gt h)

theorem small {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) {x : Point 2} (hx : x ∈ domain) :
    A * (g.factor r * (speed s m i x * r)) ≤ min (s.room m / 2) (g.cut / 3) := by
  rw [mul_left_comm (g.factor _)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (g.shrink hr hu)
    (speed_pos ..).le) (zero_le_one.trans g.protect)).trans (g.safe x hx)

end Guard
end Original

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
