module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Cross.Definition
import Mathlib.Tactic.Ring

/-! Differentiate a marked first variation along a moving
source. Both differentiations take place on this fixed lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Insertion
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Cross

variable {F : Frame} {A : Observable} {u : ℝ}

variable {f g d e : ℝ → Point 2 → ℝ}

theorem center_tangent (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (ha : IsBoundedObservable A) (h : Curve f g) (u : ℝ) :
    Tangent (fun r => center F u A (f r)) (fun r => slope F u (f r) (g r)) := by
  simpa only [center,slope,trim,sub_zero] using
    (bulk_tangent hρ hA h u 0).sub (Tangent.constant ha)

theorem first_derivative (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (ha : IsBoundedObservable A) (h : Curve f g) (u : ℝ) :
    HasDerivAt (fun r => F.mean (f r) (center F u A (f r)))
      (first F u A (f 0) (g 0)) 0 :=
  mean_derivative hρ h (center_tangent hρ hA ha h u)

theorem slope_tangent (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (h : Curve f g) (k : Curve d e) (u : ℝ) :
    Tangent (fun r => slope F u (f r) (d r)) (fun r =>
      bulk F u 0 (f r) * trim F u (g r) * trim F u (d r) + slope F u (f r) (e r)) := by
  have ht := ((bulk_tangent hρ hA h u 0).mul ((removed_curve F k u 0).field hρ)).neg
  simpa only [slope,trim,neg_mul,neg_add,neg_neg] using ht

theorem mixed_derivative (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (ha : IsBoundedObservable A) (h : Curve f g) (k : Curve d e) (u : ℝ) :
    HasDerivAt (fun r => first F u A (f r) (d r))
      (second F u A (f 0) (d 0) (g 0) + first F u A (f 0) (e 0)) 0 := by
  have hb := (bulk_tangent hρ hA h u 0).bounded.1
  have hc := ((removed_curve F h u 0).field hρ).bounded.2
  have hd := (removed_curve F k u 0).field hρ
  have h₁ : IsBoundedObservable (bulk F u 0 (f 0) * trim F u (g 0) * trim F u (d 0)) :=
    (hb.mul hc).mul hd.bounded.1
  have h₂ : IsBoundedObservable (slope F u (f 0) (e 0)) := by
    simpa only [neg_one_smul] using! (hb.mul hd.bounded.2).smul (-1:ℝ)
  refine ((mean_derivative hρ h (slope_tangent hρ hA h k u)).add
    (cov_derivative hρ h (center_tangent hρ hA ha h u) (k.field hρ))).congr_deriv ?_
  rw [mean_add (weight_tangent hρ h).bounded.1 h₁ h₂]
  unfold second first
  rw [mul_right_comm (bulk F u 0 (f 0)) (trim F u (g 0))]
  ring

end Cross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
