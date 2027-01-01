module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Polar.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Gain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Choose the differentiation order before the field neighborhood
or the desired inverse power in the screened regime. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Filter
open QFTInfra.Foundation (Point)
open scoped ContDiff

namespace Balance

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n k m : ℕ} {A B C D K L P R α β ε t z ρ : ℝ} {f : E → ℝ}


structure Choice (C ε P t : ℝ) (k : ℕ) : Prop where
  large : 1 ≤ C
  fine : ε ∈ Ioc (0:ℝ) 1
  cost : 1 ≤ P
  positive : 0 < t
  reserve : (C+12)*(6*t) ≤ ε/2
  width : 7 ≤ k
  high : P+5 ≤ k*t

theorem choose (hC : 1 ≤ C) (hε : ε ∈ Ioc (0:ℝ) 1) (hp : 1 ≤ P) :
    ∃ t k, Choice C ε P t k := by
  have hc := zero_lt_one.trans_le hC
  have he := hε.1
  let t := ε/2/(C+12)/6
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨k,hk⟩ := exists_nat_ge ((P+5)/t)
  refine ⟨t,max 7 k,hC,hε,hp,ht,?_,le_max_left ..,?_⟩
  · unfold t
    exact le_of_eq (by field_simp)
  exact (div_le_iff₀ ht).mp (hk.trans (by exact_mod_cast le_max_right 7 k))

namespace Choice
variable (u : Choice C ε P t k)
include u

theorem small : 6*t ≤ 1/10 := by
  nlinarith only [u.reserve,u.large,u.fine.2,u.positive]

theorem ratio {h : ℝ} (hh : 0 ≤ h) : (-t*h)*k+P*h ≤ -5*h := by
  linarith only [mul_le_mul_of_nonneg_right u.high hh]

theorem x {b c y : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hy : 0 ≤ y) :
    -(11/5)*b+C*c-(5/2)*y ≤
      -(21/10)*b+(C+1)*c-(12/5)*y+(-t*(b+c+y))*6 := by
  linarith only [mul_le_mul_of_nonneg_right u.small
    (show 0 ≤ b+c+y by positivity),hc]

theorem center {b c y : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hz : y ≤ (C+10)*c) :
    -(11/5)*b+(-3-ε)*c ≤ -(21/10)*b+(-3-ε/2)*c+(-t*(b+c+y))*6 := by
  linarith only [mul_le_mul_of_nonneg_right u.small hb,
    mul_le_mul_of_nonneg_right u.reserve hc,mul_le_mul_of_nonneg_left hz u.positive.le,
    mul_nonneg u.positive.le hc]

theorem center_far {b c y : ℝ} (hc : 0 ≤ c) (hz : (C+10)*c ≤ y) :
    -(21/10)*b+(C+1)*c-(12/5)*y ≤ -(21/10)*b+(-3-ε/2)*c := by
  linarith only [hz,mul_le_mul_of_nonneg_right u.large hc,
    mul_le_mul_of_nonneg_right u.fine.2 hc,hc]

end Choice
end Balance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
