module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Original.Short
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Small local loss gives strict admissibility of every pair,
both across distinct faces and within each face. -/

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

namespace Guard

variable {s m i} {τ A : ℝ} (g : Guard s m i τ A) {x y : Point 2} {r t : ℝ}

theorem near (hx : x ∈ domain) (hy : y ∈ domain) (hr : 0 < r)
    (h : QFTInfra.Foundation.radius (center s m i x - center s m i y) < g.cut) :
    A * (g.factor r * (speed s m i x * r)) ≤
      Real.sqrt (speed s m i x * speed s m i y) * (A*r) := by
  have hτ := zero_lt_one.trans g.paid
  have hu : g.factor r * speed s m i x ≤ Real.sqrt (speed s m i x * speed s m i y) := by
    refine (mul_le_mul (g.factor_le _) (g.ratio x hx y hy h)
      (speed_pos ..).le (div_pos one_pos hτ).le).trans_eq ?_
    rw [← mul_assoc,div_mul_cancel₀ _ hτ.ne',one_mul]
  rw [← mul_assoc (g.factor _),mul_left_comm A]
  exact mul_le_mul_of_nonneg_right hu (mul_nonneg (zero_le_one.trans g.protect) hr.le)

theorem separate (hx : x ∈ domain) (hy : y ∈ domain)
    (hr : 0 < r) (hr' : r ≤ 1) (ht : 0 < t) (ht' : t ≤ 1)
    (h : A*r + A*t < QFTInfra.Foundation.radius (x-y)) :
    A * (g.factor r * (speed s m i x * r)) + A * (g.factor t * (speed s m i y * t)) <
      QFTInfra.Foundation.radius (center s m i x - center s m i y) := by
  by_cases hd : QFTInfra.Foundation.radius (center s m i x - center s m i y) < g.cut
  · have ha := g.near hx hy hr hd
    rw [radius_flip] at hd
    have hb := g.near hy hx ht hd
    rw [mul_comm (speed s m i y) (speed s m i x)] at hb
    rw [distance s m i hx hy]
    refine (add_le_add ha hb).trans_lt ?_
    rw [← mul_add]
    exact mul_lt_mul_of_pos_left h (Real.sqrt_pos.mpr (mul_pos (speed_pos ..) (speed_pos ..)))
  have ha := (g.small hr hr' hx).trans (min_le_right _ _)
  have hb := (g.small ht ht' hy).trans (min_le_right _ _)
  linarith only [ha,hb,g.radius,hd]

end Guard
end Original

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
