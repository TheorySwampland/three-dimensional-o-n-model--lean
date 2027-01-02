module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the two shrinking radii after the desired order and before the physical depth. The assigned precision absorbs the full size of two raw input factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost

open Filter Real TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {k j m : ℕ} {a b c H D ε σ : ℝ}

structure Rate (k : ℕ) where
  high : ℝ
  low : ℝ
  decay : ℝ
  cap : ℝ
  power : ℝ
  positive : 0 < high
  gap : 32*((k:ℝ)+1)*high ≤ low
  margin : 8*low ≤ decay
  small : decay ≤ 1
  large : 1 ≤ cap
  price : 4*cap+8 ≤ power

namespace Rate

theorem choose (k m : ℕ) (H : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ t : Rate k, t.high ≤ a ∧ 2*t.decay ≤ b ∧ 4*t.decay ≤ c ∧ H ≤ t.cap ∧
      14+2*log (width m) ≤ t.power := by
  let d := min (b/2) (min (c/4) 1)
  have hd : 0 < d := by unfold d; positivity
  let u := max 1 H
  let v := 32*((k:ℝ)+1)
  have hv : 0 < v := by unfold v; positivity
  let t : Rate k := {
    high := min a (d/8/v)
    low := d/8
    decay := d
    cap := u
    power := max (4*u+8) (14+2*log (width m))
    positive := by positivity
    gap := by rw [mul_comm]; exact (le_div_iff₀ hv).mp (min_le_right ..)
    margin := by linarith
    small := (min_le_right ..).trans (min_le_right ..)
    large := le_max_left ..
    price := le_max_left .. }
  exact ⟨t,min_le_left ..,by change 2*d ≤ b; linarith only [show d ≤ b/2 from min_le_left ..],
    by change 4*d ≤ c; linarith only [show d ≤ c/4 from (min_le_right ..).trans (min_le_left ..)],
    le_max_right ..,le_max_right ..⟩

variable (t : Rate k)

def r (j : ℕ) := Arm.test t.high k j
def s (j : ℕ) := Arm.test t.low k j
def M (j : ℕ) := exp (t.cap*j)
def B (j : ℕ) := exp (3*t.high*j)
def E (j : ℕ) := exp (-t.decay*j)
def η (j : ℕ) := exp (-(t.power/2)*j)
def τ (j : ℕ) := exp (-(t.power+10)*j)

theorem high_le : 32*t.high ≤ t.low := by
  have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) t.positive.le
  linarith only [t.gap,h]

theorem low_pos : 0 < t.low := lt_of_lt_of_le (mul_pos (by norm_num) t.positive) t.high_le

theorem decay_pos : 0 < t.decay := lt_of_lt_of_le (mul_pos (by norm_num) t.low_pos) t.margin

theorem cap_pos : 0 < t.cap := zero_lt_one.trans_le t.large

theorem power_pos : 0 < t.power := by linarith only [t.price,t.large]

theorem shrink : 0 < t.low/((k:ℝ)+1)-t.high/((k:ℝ)+1)-6*t.high := by
  have hk : 0 < (k:ℝ)+1 := by positivity
  rw [← sub_div,sub_pos,lt_div_iff₀ hk]
  have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) t.positive.le
  linarith only [h,t.gap,t.positive]

theorem radius (j : ℕ) : t.s j ≤ t.r j := by
  have hl : t.high ≤ t.low := by linarith only [t.high_le,t.positive]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg
    (div_le_div_of_nonneg_right hl (by positivity))) (Nat.cast_nonneg _))

theorem base (j : ℕ) : t.B j ≤ t.M j := by
  have hl : 3*t.high ≤ t.cap := by
    linarith only [t.high_le,t.positive,t.margin,t.small,t.large]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _))

theorem lower (j : ℕ) : t.τ j * t.M j ≤ t.E j := by
  rw [τ,M,E,← exp_add,exp_le_exp,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [t.price,t.large,t.small]) (Nat.cast_nonneg _)

end Rate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost
end
