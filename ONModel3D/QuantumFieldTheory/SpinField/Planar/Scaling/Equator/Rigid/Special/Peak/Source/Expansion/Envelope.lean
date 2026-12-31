module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Error
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Subtraction of the common vacuum contribution costs
a sixth power of the separation, already covered by the
rough fourteenth-power series price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ}

def Schedule.ceiling (S : Schedule ν B) (V : ℝ) :=
  8*S.high^2*S.M^2 + V*((S.M+S.M)*(S.M+S.M))

variable {F : Frame} {S : Schedule F.ν B} {a l q x b u v r V D : ℝ}
    {z : Site} {f g ω : Point 2 → ℝ}

namespace Line

variable (h : Line F S a l q x b u v z f g ω)

include h

theorem price {Y Z : Family} (hr : r ∈ Icc l b) (hv : |V| ≤ D*b^(-(6:ℝ)))
    (hy : Leg F S.P b 0 Y (S.high*r^(-(7:ℝ))))
    (hz : Leg F S.P b z Z (S.high*r^(-(7:ℝ)))) :
    Series (S.ceiling D * r^(-(14:ℝ)))
      (fun t => measured F (affine f g (t/2)) Y Z - V * F.mass (affine f g (t/2))^2) := by
  have ht := h.segment.mass_series S.P.wall
  have hp := h.ready.positive.trans_le hr.1
  have hb := h.range.1
  have he := (rpow_le_rpow_of_nonpos hp hr.2 (by norm_num : -(6:ℝ) ≤ 0)).trans
    (rpow_le_rpow_of_exponent_ge hp (hr.2.trans hb.2) (by norm_num : -(14:ℝ) ≤ -6))
  have hd := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hv)
    (rpow_pos_of_pos hb.1 (-(6:ℝ)))
  have hh := ht.product ht
  have hw := (hy.series hz h.segment h.distance).sub (hh.scale V)
  refine (hw.mono ?_).congr fun t _ => by rw [sq]
  rw [Schedule.ceiling,add_mul _ _ (r^(-(14:ℝ)))]
  apply add_le_add
  · rw [show r^(-(14:ℝ)) = (r^(-(7:ℝ)))^2 by rw [← rpow_mul_natCast hp.le]; norm_num]
    exact le_of_eq (by ring)
  have hm := h.segment.nonneg
  exact (mul_le_mul_of_nonneg_right (hv.trans (mul_le_mul_of_nonneg_left he hd))
    (by positivity : 0 ≤ (S.M+S.M)*(S.M+S.M))).trans_eq (by ring)

theorem weighted_series (hv : |V| ≤ D*b^(-(6:ℝ))) :
    Series (S.ceiling D * l^(-(14:ℝ))) (weighted F a u v z f g ω V) := by
  have ht := h.price ⟨le_refl l,h.left.1.trans h.left.2⟩ hv
    (h.original (by simp) h.left) (h.original (by simp) h.right)
  refine ht.congr fun t _ => ?_
  rw [weighted,response,Cloud.pair_leg,sub_mul]
  rfl

theorem adjusted_series (hr : r ∈ Icc l b) (hv : |V| ≤ D*b^(-(6:ℝ))) :
    Series (S.ceiling D * r^(-(14:ℝ))) (adjusted F a u v z f g ω V r) :=
  h.price hr hv (h.modified (by simp) h.left hr) (h.modified (by simp) h.right hr)

end Line

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
