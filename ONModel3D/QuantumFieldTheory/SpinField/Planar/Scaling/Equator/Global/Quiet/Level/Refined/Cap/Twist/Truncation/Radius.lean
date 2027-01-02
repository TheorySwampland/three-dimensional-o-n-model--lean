module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Truncation.Level
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same radius controls the reciprocal disk and its square, leaving room for the full annular collar at every sufficiently late truncation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Truncation

open Filter Real Set Metric
open Refined.Dyadic (step)
open Boost.Collar (gap)
open scoped Topology

variable {L b r t A P Z : ℝ} {j : ℕ}

def radius (L : ℝ) : ℝ := 1 - Boost.Collar.gap L/8

theorem range (hL : 0 ≤ L) : radius L ∈ Ioo (0:ℝ) 1 := by
  unfold radius
  constructor <;> linarith only [Boost.Collar.positive L,Boost.Collar.small hL]

theorem inner (L : ℝ) : 1-Boost.Collar.gap L ≤ radius L := by
  unfold radius
  linarith only [Boost.Collar.positive L]

theorem square (hL : 0 ≤ L) : (radius L * radius L)⁻¹ ≤ 1+Boost.Collar.gap L := by
  have hp := (range hL).1
  have hg := Boost.Collar.positive L
  have hl : 1-Boost.Collar.gap L/4 ≤ radius L * radius L := by
    unfold radius
    linarith only [sq_nonneg (Boost.Collar.gap L)]
  rw [inv_eq_one_div,div_le_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+Boost.Collar.gap L by positivity))
  nlinarith only [hg,mul_le_mul_of_nonneg_left (Boost.Collar.small hL) hg.le]

theorem outer (hL : 0 ≤ L) : 1/radius L ≤ 1+Boost.Collar.gap L := by
  have hr := range hL
  rw [one_div]
  exact ((inv_le_inv₀ hr.1 (mul_pos hr.1 hr.1)).mpr
    (mul_le_of_le_one_right hr.1.le hr.2.le)).trans (square hL)

theorem separation (hb : 0 < b) (ht : t ∈ Ioo (1:ℝ) 2) :
    ∀ᶠ L : ℝ in atTop, 128*step t (level L) ≤ b-b*radius L := by
  filter_upwards [tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const
    (show 0 < b*exp (-2)/6144 by positivity)] with L hs
  have he := mul_le_mul_of_nonneg_left hs.le (exp_pos (-L)).le
  rw [radius,Boost.Collar.gap,neg_add,exp_add]
  linarith only [width L ht,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Truncation
end
