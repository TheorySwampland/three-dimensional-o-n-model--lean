module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Unit.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Unit.Flux
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The finite connected two-hole moment transforms with length degree two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open QFTInfra.Foundation (Point radius)
open Selection.Speed (spacing)
open scoped Topology

namespace Unit

variable {F : Frame} {B : ℝ}


open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)

theorem mean (h : 0 < B) (F : Frame) (f : Point 2 → ℝ) (X : Observable) (c : ℝ) :
    (frame F B).mean (pull F B f) (c • X) = c * F.mean f X := by
  have hw : (frame F B).weight (pull F B f) = F.weight f := by
    funext σ; rw [Frame.weight,field h,Frame.weight]
  rw [Frame.mean,hw,Frame.mean,Gap.Pressure.tilted,Gap.Pressure.tilted]
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,mul_div_assoc]; rfl

theorem insert (h : 0 < B) (F : Frame) (f ω : Point 2 → ℝ) (z : Site) (u : ℝ) :
    (frame F B).insert (u/B) z (pull F B f) (lengths B ω) =
      B^3 • F.insert u z f ω := by
  rw [Frame.insert,removed h,field h,correction h,point h,position h,pull,position h,
    Frame.insert]
  have hr := ratio_pos F B
  change (shift z (B^3 • F.A) * _) - _ = _
  rw [shift_smul]
  funext σ
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  field_simp

theorem paired (h : 0 < B) (F : Frame) (f ω : Point 2 → ℝ) (z : Site) (u v : ℝ) :
    (frame F B).pair (u/B) (v/B) z (pull F B f) (lengths B ω) =
      B^6 * F.pair u v z f ω := by
  have hi (X Y : Observable) : (B^3 • X) * (B^3 • Y) = B^6 • (X * Y) := by
    funext σ
    simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
    ring
  rw [Frame.pair,Frame.one,Frame.one,insert h,insert h,hi,mean h,mean h,mean h,
    Frame.pair,Frame.one,Frame.one]
  ring

theorem moment (h : 0 < B) (F : Frame) (f ω : Point 2 → ℝ) (u v a R : ℝ) (i : Fin 3) :
    (frame F B).moment (u/B) (v/B) (a/B) (R/B) (pull F B f) (lengths B ω) i =
      B^2 * F.moment u v a R f ω i := by
  rw [Frame.moment,Frame.moment,extent h,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : (frame F B).position z i = F.position z i / B :=
    (eq_div_iff h.ne').mpr (by rw [mul_comm]; exact congrFun (position h F z) i)
  rw [scaled_cut h,scaled_cut h,position h,time h,paired h,hz]
  field_simp

end Unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
