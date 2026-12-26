module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Weight
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Independent
import Mathlib.Tactic

/-! A Cauchy test at half the period gives a lower bound with a constant independent of the aspect ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}
open MeasureTheory
open Direction (layerMean)
open Stationary (law pair)

variable {a J t ε : ℝ} {m : ℕ}

theorem Ordered.lower (ho : Ordered N β) (hβ : 0 ≤ β) : Lower N β := by
  obtain ⟨a,ha,J,hJ,hord⟩ := ho
  obtain ⟨A,hA,hcap⟩ := independent N (show 0 < √(a/4) by positivity)
  refine ⟨Real.log A + d N * Real.log (4 * J / a) - Real.log ((a / 2)^2), ?_⟩
  intro r hr
  filter_upwards [even,hord] with L hL h
  obtain ⟨m,hm,he⟩ := time hL hr
  have hq := (pow_le_pow_left₀ (half_pos ha).le (pair_high hβ ha hJ hr hm he h.1 h.2) 2).trans
    (Stationary.event_sq hβ hm (measurable_close N L _ _))
  rw [← he] at hq
  have ht := theta_pos N hβ hL hr
  have hr' := radius_pos ha hJ L hr
  have hw : (a / 2)^2 ≤ theta N L β r * (A * radius a J L r ^ (N.val-1)) :=
    hq.trans (mul_le_mul_of_nonneg_left (hcap L β _ hr') ht.le)
  have hl := Real.log_le_log (by positivity) hw
  rw [Real.log_mul ht.ne' (by positivity), Real.log_mul hA.ne' (by positivity),
    Real.log_pow (radius a J L r), log_radius ha hJ L hr, Nat.cast_sub N.pos, Nat.cast_one] at hl
  unfold d H
  linarith only [hl]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
