module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Move two tangent circles while holding the position and tangent
at the two outer endpoints fixed. The coordinates are signed geodesic
curvatures. Tangency gives a fractional linear relation between their
increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc

open Real Set

def launch := {p : ℝ × ℝ | |p.1| ≤ 10 ∧ |p.2| ≤ 10 ∧ 1/4 ≤ |p.1 - p.2|}

def core := {p : ℝ × ℝ | |p.1| ≤ 8 ∧ |p.2| ≤ 8 ∧ 1/2 ≤ |p.1 - p.2|}

def small := Icc (0:ℝ) (1/1000)

/-- The horizontal coordinate of an endpoint, divided by its chord
distance w to the junction. -/
def side (a w : ℝ) := √(1 - (1+a^2)*w^2/4)

/-- Squared chord distance between the two endpoints, divided by w². -/
def spread (p : ℝ × ℝ) (w : ℝ) :=
  2 + 2 * side p.1 w * side p.2 w - (1+p.1*p.2)*w^2/2

def ratio (p : ℝ × ℝ) (w : ℝ) := spread p w / (p.1-p.2)

def clock (p : ℝ × ℝ) (w t : ℝ) := t / (1+t*ratio p w)

def pair (w t : ℝ) (p : ℝ × ℝ) := (p.1+t,p.2+clock p w t)

variable {a w t u : ℝ} {p : ℝ × ℝ}

theorem root_lower (ha : |a| ≤ 10) (hw : w ∈ small) :
    (99/100:ℝ) ≤ 1 - (1+a^2)*w^2/4 := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg a) ha 2
  rw [sq_abs] at h₁
  have h₂ := pow_le_pow_left₀ hw.1 hw.2 2
  linarith only [mul_le_mul (add_le_add (le_refl (1:ℝ)) h₁) h₂
    (sq_nonneg w) (by positivity)]

theorem side_sq (ha : |a| ≤ 10) (hw : w ∈ small) :
    (side a w)^2 = 1 - (1+a^2)*w^2/4 :=
  sq_sqrt (le_trans (by norm_num) (root_lower ha hw))

theorem side_le (a w : ℝ) : side a w ≤ 1 :=
  sqrt_le_one.mpr (sub_le_self _ (by positivity))

theorem side_nonneg (a w : ℝ) : 0 ≤ side a w := sqrt_nonneg _

theorem gap (hp : p ∈ launch) : p.1-p.2 ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (by norm_num) hp.2.2)

theorem ratio_bound (hp : p ∈ launch) (hw : w ∈ small) : |ratio p w| ≤ 20 := by
  have hs := mul_le_mul (side_le p.1 w) (side_le p.2 w) (side_nonneg p.2 w) zero_le_one
  have ha := mul_le_mul hp.1 hp.2.1 (abs_nonneg p.2) (by norm_num)
  rw [← abs_mul] at ha
  have hb := (abs_add_le (1:ℝ) (p.1*p.2)).trans (add_le_add le_rfl ha)
  have hc := mul_le_mul hb (pow_le_pow_left₀ hw.1 hw.2 2) (sq_nonneg w) (by positivity)
  rw [abs_one] at hc
  have hd : |(1+p.1*p.2)*w^2| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg w)]
    linarith only [hc]
  rw [ratio,abs_div,div_le_iff₀ (abs_pos.mpr (gap hp)),spread]
  have hn := mul_nonneg (side_nonneg p.1 w) (side_nonneg p.2 w)
  exact abs_le.mpr ⟨by linarith only [hp.2.2,hn,(abs_le.mp hd).2],
    by linarith only [hp.2.2,hs,(abs_le.mp hd).1]⟩

theorem denominator (hp : p ∈ launch) (hw : w ∈ small) (ht : t ∈ small) :
    1+t*ratio p w ∈ Icc (1/2:ℝ) 2 := by
  have h := mul_le_mul ht.2 (ratio_bound hp hw) (abs_nonneg _) (by norm_num)
  rw [← abs_of_nonneg ht.1,← abs_mul] at h
  exact ⟨by linarith only [(abs_le.mp h).1],by linarith only [(abs_le.mp h).2]⟩

theorem clock_eq (hp : p ∈ launch) (hw : w ∈ small) (ht : t ∈ small) :
    (p.1-p.2) * (t-clock p w t) = t * clock p w t * spread p w := by
  have hd : 0 < 1+t*ratio p w := lt_of_lt_of_le (by norm_num) (denominator hp hw ht).1
  have he : clock p w t * (1+t*ratio p w) = t := div_mul_cancel₀ _ hd.ne'
  have ha : ratio p w * (p.1-p.2) = spread p w := div_mul_cancel₀ _ (gap hp)
  rw [← ha]
  linear_combination -(p.1-p.2) * he

theorem clock_zero (p : ℝ × ℝ) (w : ℝ) : clock p w 0 = 0 := zero_div _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc
end
