module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Translation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pass the determinant and exchange inequalities to a common
remote sequence. Only the lower limit of the six-point ratio is
needed. In particular no independent convergence theorem for the
mixed charge is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY (evaluation freeState)
open Bridge Bridge.Arm Dipole
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
  (free_at_chi betaChi_pos)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ}

variable {b : ℕ → Site} {x y : Site} {a c : ℝ}

private theorem positive (hν : IsFreeBoundaryState betaChi ν) (z : Site) :
    0 < twoPoint ν z := by
  rw [free_unique hν free_at_chi]
  exact spinTwoPoint_pos betaChi_pos _

/-- The lower limit form of (8) in `xy-threshold/dormant/residence.md`.
The two-point factor on the left has not been divided out. -/
theorem Remote.eventually_gt (hb : Remote ν b) (hν : IsFreeBoundaryState betaChi ν)
    (hp : IsVisit betaChi P)
    (hc : twoPoint ν (y-x) * c <
      Charge.kernel ν (y-x) * (twoPoint ν x - twoPoint ν (y-x)) -
        fourPoint ν y 0 x x * P (y-x)) :
    ∀ᶠ n in atTop, c < mixed ν y x 0 (b n) / twoPoint ν (b n) := by
  have h₁ := (((hb.shift y).const_mul (twoPoint ν x)).sub_const (twoPoint ν (y-x))).const_mul
    (Charge.kernel ν (y-x))
  have h₂ := (hb.visit hν hp x y).const_mul (fourPoint ν y 0 x x)
  have ht := h₁.sub h₂
  rw [mul_one] at ht
  filter_upwards [ht.eventually (lt_mem_nhds hc)] with n hn
  have hG := positive hν (b n)
  have h := div_le_div_of_nonneg_right (six_point_lower hν (b n) x y) hG.le
  rw [mul_div_assoc, sub_div, mul_div_assoc, mul_div_cancel_left₀ _ hG.ne',
    add_div, mul_div_assoc, mul_div_assoc (fourPoint _ _ _ _ _)] at h
  exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hn (sub_le_iff_le_add.mpr h))
    (positive hν _).le

/-- The error has two small visits. The first comes from the
translated sink. For the second use the ordinary triangle. -/
theorem product_error (hν : IsFreeBoundaryState betaChi ν) (hp : IsVisit betaChi P)
    (hx : P x ≤ a) (hxy : P (x-y) ≤ a) (hyx : P (y-x) ≤ a) :
    fourPoint ν y 0 x x * P (y-x) ≤ a^2 * (twoPoint ν x + twoPoint ν (y-x)) := by
  have hg := (positive hν x).le
  have hd := (positive hν (y-x)).le
  have hf := (fixed_factor hν hp x y).trans (add_le_add
    (mul_le_mul_of_nonneg_right hxy hg) (mul_le_mul_of_nonneg_left hx hd))
  exact (mul_le_mul hf hyx (hp.pos _).le
    (add_nonneg (mul_nonneg ((hp.pos _).le.trans hx) hg)
      (mul_nonneg hd ((hp.pos _).le.trans hx)))).trans_eq (by ring)

/-- If the visits are already small on the two shells, the second
moment has a strictly positive excess over the vacuum. -/
theorem Remote.eventually_mixed (hb : Remote ν b) (hν : IsFreeBoundaryState betaChi ν)
    (hp : IsVisit betaChi P)
    (hx : P x ≤ a) (hxy : P (x-y) ≤ a) (hyx : P (y-x) ≤ a)
    (hG : 8 * twoPoint ν (y-x) ≤ twoPoint ν x)
    (hk : 8 * a^2 < Charge.kernel ν (y-x)) :
    ∀ᶠ n in atTop, 4 * Charge.kernel ν (y-x) < mixed ν y x 0 (b n) / twoPoint ν (b n) := by
  apply hb.eventually_gt hν hp
  have hs := add_pos (positive hν x) (positive hν (y-x))
  have hK := Charge.kernel_nonneg hν (y-x)
  have he := product_error hν hp hx hxy hyx
  linarith only [he, mul_lt_mul_of_pos_right hk hs, mul_le_mul_of_nonneg_left hG hK,
    mul_nonneg hK (positive hν (y-x)).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower
end
