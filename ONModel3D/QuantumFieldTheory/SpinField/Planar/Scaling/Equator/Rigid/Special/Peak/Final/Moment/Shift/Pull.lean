module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Joint.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Band.Exact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Common
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Abel

/-! Translation of the actual holes commutes with pulling back the source and the logarithmic length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Filter Critical NonGaussian MeasureTheory Stress.Fixed Stress.Fixed.Construction
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_shift shift_zero shift_sub shift_smul)
open Kernel.Joint (pull)
open Asymmetric (Decay vacuum)
open Source.Cloud (leg)
open Source.Insertion (cov)

namespace Shift

variable {F : Frame} {f ω : Point 2 → ℝ} {c : Point 2} {B A σ : ℝ} {X Y : Observable}

theorem decay (h : Decay σ A c f) (F : Frame) (j : Site) :
    Decay σ A (c-F.position j) (pull F j f) := by
  have e (x : Point 2) : x-(c-F.position j) = x+F.position j-c := by abel
  constructor
  · intro y
    rw [e]
    exact h.size _
  intro y x hxy
  have he := dist_add_right y x (F.position j)
  have hp := h.smooth _ _ (he.trans_le hxy)
  rw [e,← he]
  exact hp

theorem correction (F : Frame) (j z : Site) (v : ℝ) (ω : Point 2 → ℝ) :
    F.correction v (z+j) ω = F.correction v z (pull F j ω) := by
  rw [Frame.correction,Frame.correction,Frame.position_add,pull]

theorem weight (F : Frame) (j : Site) (f : Point 2 → ℝ) :
    F.weight f = shift j (F.weight (pull F j f)) := by
  funext τ
  change exp (∫ x, f x * F.point x τ) = _
  rw [← integral_add_right_eq_self _ (F.position j)]
  simp only [Frame.point_shift]
  rfl

theorem removed (F : Frame) (j z : Site) (u : ℝ) (f : Point 2 → ℝ) :
    pull F j (F.removed u (z+j) f) = F.removed u z (pull F j f) := by
  funext y
  simp only [pull,Frame.removed,Frame.position_add,add_sub_add_right_eq_sub]

theorem product (j : Site) (X Y : Observable) : shift j (X*Y) = shift j X * shift j Y := rfl

theorem insert (F : Frame) (j z : Site) (v : ℝ) (f ω : Point 2 → ℝ) :
    F.insert v (z+j) f ω = shift j (F.insert v z (pull F j f) (pull F j ω)) := by
  have hn : pull F j (-F.removed v (z+j) f) = -F.removed v z (pull F j f) :=
    congrArg Neg.neg (removed F j z v f)
  rw [Frame.insert_mask,Frame.insert_mask,Frame.mask,Frame.mask,shift_sub,product,
    weight F j,hn,shift_shift,shift_smul,correction,Frame.position_add,Frame.point_shift]
  simp only [pull,add_comm j z]

end Shift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
