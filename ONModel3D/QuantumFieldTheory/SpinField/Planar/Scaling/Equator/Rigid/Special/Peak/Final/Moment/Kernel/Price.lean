module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Increment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the source amplitude as the first radius. The remaining dyadic sum costs at most a quadratic factor in that amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel

open Filter MeasureTheory Real Set Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile
open Insertion (Frame PositiveSource CompactSource)
open Price (Paid)
open Source.Tail
open Source.Tail.Center (Window screen extra)
open Gap.Infinity (reduced reduced_bounded reduced_support reduced_invariant reduced_price reduced_mean)

variable {F : Frame} {f : Point 2 → ℝ} {X Y : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B C D J K M P R p k w : ℝ}
    {n d : ℕ}

def price (F : Frame) (f : Point 2 → ℝ) (A C D J R p : ℝ) :=
  C * 20000^p * D * A^2 * R^(-p) * budget F f J R

variable (h : Setup F f A B C D J R p n d)
include h

theorem Setup.price_nonneg : 0 ≤ price F f A C D J R p := by
  have hc := h.cost
  have hd := zero_lt_one.trans_le h.allowance
  have hr := lt_of_lt_of_le (by norm_num : (0:ℝ) < 10^6) h.setting.radius
  have hm := budget_nonneg F f J R
  unfold price
  positivity

theorem Setup.start : |response F f R (A*1)| ≤ price F f A C D J R p := by
  have hh := h.transfer h.unit h.size (one_paid _ _)
  rw [one_mul] at hh
  rw [mul_one,response,abs_of_nonneg (prediction_nonneg ..)]
  have hc := h.cost
  have ha := zero_lt_one.trans_le h.unit
  have hr := lt_of_lt_of_le (by norm_num : (0:ℝ) < 10^6) h.setting.radius
  have hm := budget_nonneg F f J R
  have hp : A^p ≤ D*A^2 := by
    refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg _) h.allowance)
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le h.unit (by norm_num; linarith only [h.exponent.2])
  have hb := mul_le_mul_of_nonneg_left hp (show 0 ≤ C * 20000^p * R^(-p) *
    budget F f J R by positivity)
  refine hh.trans (le_trans ?_ (hb.trans_eq ?_))
  · exact le_of_eq (by ring)
  unfold price
  ring

theorem Setup.step (hk : k ∈ Icc 1 (R/J/A)) (hw : w ∈ Icc k (2*k)) :
    |response F f R (A*w) - response F f R (A*k)| ≤ price F f A C D J R p * k^(-1/8:ℝ) := by
  have ha := zero_lt_one.trans_le h.unit
  have hk' := zero_lt_one.trans_le hk.1
  have hl : A ≤ A*k := le_mul_of_one_le_right ha.le hk.1
  have hr : A*k ≤ R/J := by rw [mul_comm]; exact (le_div_iff₀ ha).mp hk.2
  have hw' : A*w ∈ Icc (A*k) (2*(A*k)) :=
    ⟨mul_le_mul_of_nonneg_left hw.1 ha.le,
      (mul_le_mul_of_nonneg_left hw.2 ha.le).trans_eq (mul_left_comm ..)⟩
  have hc := h.cost
  have hd := zero_lt_one.trans_le h.allowance
  have hR := lt_of_lt_of_le (by norm_num : (0:ℝ) < 10^6) h.setting.radius
  have hm := budget_nonneg F f J R
  have hp : (A*k)^(p+(-5/4:ℝ)) ≤ A*k^(-1/8:ℝ) :=
    (rpow_le_rpow_of_exponent_le (h.unit.trans hl)
      (show p+(-5/4:ℝ) ≤ -1/8 by linarith only [h.exponent.2])).trans
      ((rpow_le_rpow_of_nonpos hk' (le_mul_of_one_le_left hk'.le h.unit)
        (by norm_num : (-1/8:ℝ) ≤ 0)).trans
        (le_mul_of_one_le_left (by positivity) h.unit))
  have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ C*20000^p*R^(-p)*D*A*budget F f J R by positivity)
  rw [rpow_add (mul_pos ha hk')] at hh
  refine (h.increment hl hr hw').trans (le_trans ?_ (hh.trans_eq ?_))
  · exact le_of_eq (by ring)
  unfold price
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel
end
