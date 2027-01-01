module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Endpoint.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Algebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The zero scalar leg permits charging a pure magnetic endpoint
at the same price as the counterterm of a scalar insertion. -/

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


open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Expansion (bill)

theorem zero_posted (h : F.Ready P r) (hd : r ≤ d) (z : Site) :
    Posted F P d z (fun _ => 0) 0 := by
  have he : shift z (0 : Observable) = 0 := rfl
  have hp := post (Y := 0) h hd (.of_continuous continuous_const) (fun _ _ _ => rfl) z
  simpa only [he,Frame.mask,zero_mul,bill,Equator.Quiet.Profile.Primitive.prediction_zero,
    mul_zero] using hp

def cost {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ}
    (S : Schedule ν B) := max S.high (2*B*Source.Expansion.magnetic S.P)

theorem widen (hx : Leg F S.P d z X (S.high*r^(-(7:ℝ)))) (hr : 0 < r) :
    Leg F S.P d z X (cost S*r^(-(7:ℝ))) := by
  obtain ⟨U,V,L,H,c,hu,hv,hl,he⟩ := hx
  exact ⟨_,_,_,_,_,hu,hv,hl.trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)),he⟩

theorem spin_leg (h : F.Ready S.P r) (hd : r ≤ d)
    (hu : Posted F S.P d z X K) (hc : K ≤ Source.Expansion.magnetic S.P * r^(-(6:ℝ))) :
    Leg F S.P d z (fun f => f (F.position z) • X f) (cost S*r^(-(7:ℝ))) := by
  refine ⟨_,_,_,_, -1,zero_posted h hd z,hu,?_,fun f => by simp⟩
  rw [zero_add,abs_neg,abs_one,mul_one]
  have hp := h.positive
  have hB := S.field
  have hm := magnetic_pos S.P
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*B)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul (le_max_right ..) (rpow_le_rpow_of_exponent_ge hp
    (by linarith only [h.small]) (by norm_num)) (by positivity)
    ((show 0 ≤ 2*B*Source.Expansion.magnetic S.P by positivity).trans (le_max_right ..))

end Endpoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
