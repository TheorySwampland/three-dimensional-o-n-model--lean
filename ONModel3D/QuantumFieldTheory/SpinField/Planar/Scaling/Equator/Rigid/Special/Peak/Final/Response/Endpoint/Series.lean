module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Endpoint.Price
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Radius-uniform coefficient prices for the endpoint covariance
multiplied by the normalized partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open Source.Expansion (Family affine Series Line Schedule)
open Source.Lattice (Window)
open Source.Insertion (cov coefficient)

namespace Endpoint

open Source.Expansion (Posted Leg post magnetic magnetic_pos)
open Equator.Quiet.Profile.Insertion (Pricing)

variable {F : Frame} {a B C H K l r d q x b u v w : ℝ} {z j : Site}
    {P : Pricing F.ν B} {S : Schedule F.ν B} {X : Family}
    {f g ω : Point 2 → ℝ}


open Source.Tail (Patch leg_series)

theorem measured (h : Line F S a l q x b u v z f 0 ω) (hw : Patch F S.P f g S.M)
    (hm : S.M = F.mass f) (e : Mode) :
    Series (8*(cost S)^2*l^(-(14:ℝ))*S.P.C^2)
      (fun t => pair F a u v z (affine f g (t/2)) ω e * partition F f g t) := by
  have hs := leg_series hw (sensor_price h (by simp) h.left e.1)
    (sensor_price h (by simp) h.right e.2) h.distance
  have hh := hw.normalize hm hs
  rw [show l^(-(14:ℝ)) = (l^(-(7:ℝ)))^2 by
    rw [← rpow_mul_natCast h.ready.positive.le]; norm_num]
  refine (hh.mono (le_of_eq (by ring))).congr fun t _ => ?_
  rw [partition,← mul_div_assoc]
  rfl

theorem moved_series (h : Line F S a l q x b u v z f 0 ω) (hw : Patch F S.P f g S.M)
    (hm : S.M = F.mass f) (e : Mode) (hr : r ∈ Icc l b) :
    Series (8*(cost S)^2*r^(-(14:ℝ))*S.P.C^2)
      (fun t => moved F a u v r z (affine f g (t/2)) ω e * partition F f g t) := by
  have hs := leg_series hw (replace_price h (by simp) h.left hr e.1)
    (replace_price h (by simp) h.right hr e.2) h.distance
  have hh := hw.normalize hm hs
  rw [show r^(-(14:ℝ)) = (r^(-(7:ℝ)))^2 by
    rw [← rpow_mul_natCast (h.ready.positive.le.trans hr.1)]; norm_num]
  refine (hh.mono (le_of_eq (by ring))).congr fun t _ => ?_
  rw [partition,← mul_div_assoc]
  rfl

end Endpoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
