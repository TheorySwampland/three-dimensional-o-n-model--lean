module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite.Update
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Equate the cleared quotients before taking absolute values, so that the denominator discrepancy is paid only once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite

open Finset UniqueCFT.Report PowerSeries
open Meet.Taylor (response series partition)
open WordJet (read)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)

variable {X : Type} [Fintype X] {p q : Law X} {H V f : X → ℝ}
    {d I n i : ℕ} {w : ℝ}

def combined (d : ℕ) := excess d + charge d + excess d + limit d * charge d
def price (d : ℕ) := 2 * combined d + (2 * limit d) * (2 * limit d)^d

theorem combined_pos (d : ℕ) : 0 < combined d := by
  have h₁ := zero_lt_one.trans_le (limit_one d)
  have h₂ := excess_pos d
  have h₃ := charge_pos d
  unfold combined
  positivity

theorem price_pos (d : ℕ) : 0 < price d := by
  have h₁ := zero_lt_one.trans_le (limit_one d)
  have h₂ := combined_pos d
  unfold price
  positivity

theorem combine {r s u v a b e : ℝ}
    (h₁ : |r*u - a| ≤ excess d * e) (h₂ : |a-b| ≤ charge d * e)
    (h₃ : |s*v - b| ≤ excess d * e) (h₄ : |u-v| ≤ charge d * e) (hs : |s| ≤ limit d) :
    |r-s| * |u| ≤ combined d * e := by
  rw [← abs_mul,show (r-s)*u = (r*u-a)+(a-b)-(s*v-b)-s*(u-v) by ring]
  have hm : |s*(u-v)| ≤ limit d * (charge d * e) := by
    rw [abs_mul]
    exact mul_le_mul hs h₄ (abs_nonneg _) (zero_le_one.trans (limit_one _))
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) hm).trans_eq ?_)
  unfold combined
  ring

theorem unscale {r s u : ℝ} (hw : 0 < w)
    (hr : |r| ≤ limit d * max 1 (w^d)) (hs : |s| ≤ limit d * max 1 (w^d))
    (hc : 2 * limit d * w ≤ 1 →
      |u-1| ≤ limit d * w ∧ |r-s| * |u| ≤ combined d * w^d) :
    |r-s| ≤ price d * w^d := by
  have h₁ := zero_lt_one.trans_le (limit_one d)
  have h₂ := combined_pos d
  rw [price,add_mul]
  rcases le_total (2 * limit d * w) 1 with h|h
  · obtain ⟨hu,hb⟩ := hc h
    have hl : 1/2 ≤ |u| := by linarith only [(abs_le.mp hu).1,h,le_abs_self u]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    linarith only [hb,mul_le_mul_of_nonneg_left hl (abs_nonneg (r-s))]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have hm : max 1 (w^d) ≤ (2*limit d*w)^d := max_le (one_le_pow₀ h)
    (pow_le_pow_left₀ hw.le (le_mul_of_one_le_left hw.le
      (one_le_mul_of_one_le_of_one_le one_le_two (limit_one d))) _)
  rw [mul_pow] at hm
  linarith only [abs_sub r s,hr,hs,mul_le_mul_of_nonneg_left hm h₁.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite
end
