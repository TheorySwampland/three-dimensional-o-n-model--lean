module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Outer.Increment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The entire exterior of the central truncation contributes a
summable error with the original inverse-distance power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Equator.Quiet.Profile
open Insertion (Frame PositiveSource CompactSource)
open Price (Paid)

variable {F : Frame} {f : Point 2 → ℝ} {z : Site} {X Y : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {B M J L P k w R p C : ℝ}

namespace Outer

variable {s t : ℝ}

def factor (A D C : ℝ) := Center.total * (D*A*C^(5/4:ℝ))

theorem factor_pos {A D : ℝ} (ha : 0 < A) (hd : 0 < D) (hc : 0 < C) :
    0 < factor A D C := mul_pos Center.total_pos (by positivity)

variable {A D : ℝ} {N : ℕ} (h : Window F R z f X Y B M J L P)
    (d : Placement F R z) (ha : Price.Rate A) (hd : Shield.Packing D N)
    (hn : N ≤ Center.pin F) (hν : IsFreeBoundaryState betaChi F.ν)
    (hc : 1 ≤ C) (hr : C ≤ R)

include h d ha hd hn hν hc hr

theorem compare :
    |Expansion.raw F (field F R z f) (X * shift z Y) -
      Center.signal F (field F R z f) X Y z (R/C)| ≤ factor A D C*M*J*L*P*R^(-5/4:ℝ) := by
  have hp := zero_lt_one.trans_le hc
  have hR := hp.trans_le hr
  have hk := (one_le_div hp).mpr hr
  obtain ⟨T,hT,ht⟩ := finish h.positive.toCompactSource F hk
  have hP := (prediction_nonneg ..).trans h.price
  have hM := (h.paid 1 le_rfl).nonneg
  have hJ := zero_lt_one.trans_le h.large
  have hL := zero_lt_one.trans_le h.unit
  have hc' := hd.pos
  have ha' := ha.pos
  have hs : 0 ≤ D*M*(A*P*L)*J := by positivity
  have hh := tail_sum (G := Center.signal F (field F R z f) X Y z) hk hT hs
    (fun _ h₁ _ h₂ => (increment h d ha hd hn hν h₁ h₂).trans_eq (by ring))
  unfold Center.signal at hh ⊢
  rw [ht] at hh
  refine hh.trans_eq ?_
  unfold factor
  rw [div_rpow hR.le hp.le,show (-5/4:ℝ) = -(5/4) by ring,rpow_neg hR.le,rpow_neg hp.le,div_eq_mul_inv,inv_inv]
  ring

theorem combined (hp : p ≤ 9/8)
    (hh : |Center.signal F (field F R z f) X Y z (R/C)| ≤ C*M*J*L*P*R^(-p)) :
    |Expansion.raw F (field F R z f) (X * shift z Y)| ≤
      (factor A D C+C)*M*J*L*P*R^(-p) := by
  have hi := compare h d ha hd hn hν hc hr
  have hP := (prediction_nonneg ..).trans h.price
  have hM := (h.paid 1 le_rfl).nonneg
  have hJ := zero_lt_one.trans_le h.large
  have hL := zero_lt_one.trans_le h.unit
  have hK := factor_pos ha.pos hd.pos (zero_lt_one.trans_le hc)
  have he := rpow_le_rpow_of_exponent_le (hc.trans hr)
    (show (-5/4:ℝ) ≤ -p by linarith only [hp])
  have hx := hi.trans (mul_le_mul_of_nonneg_left he (by positivity))
  linarith only [hh,hx,abs_sub_abs_le_abs_sub
    (Expansion.raw F (field F R z f) (X * shift z Y)) (Center.signal F (field F R z f) X Y z (R/C))]

end Outer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
