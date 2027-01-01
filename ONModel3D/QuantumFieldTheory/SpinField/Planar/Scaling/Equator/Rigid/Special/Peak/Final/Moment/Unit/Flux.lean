module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Unit.Frame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The scalar has degree three and its primitive vector has degree four. The count itself does not change. -/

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


open Rigid.Special.WallFilter (grad)
open Rigid.Special.WallFilter.Lattice (pair)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Stress.Fixed.Construction

theorem defect (h : 0 < B) (F : Frame) (i : Fin 3) :
    (frame F B).defect i = B^4 • F.defect i := by
  funext σ
  simp only [Frame.defect,Primitive.defect,Pi.add_apply,Pi.smul_apply,grad,
    Displacement.central,smul_eq_mul,Pi.sub_apply,time h]
  change B^4 * F.V i σ + _ = _
  simp only [frame,Pi.smul_apply,shift_smul,smul_eq_mul]
  ring

theorem scaled_pair (n : ℕ) (w v : Site → ℝ) (Y : Observable) (c : ℝ)
    (he : ∀ z, w z * c = v z) : pair n w (c • Y) = pair n v Y := by
  unfold pair
  apply Finset.sum_congr rfl
  intro z _
  rw [shift_smul,smul_smul,he]

theorem clip (h : 0 < B) (F : Frame) (u : ℝ) (z : Site) :
    (frame F B).clip (u/B) z * B^3 = F.clip u z := by
  rw [Frame.clip,scaled_cut h,position h,time h,Frame.clip]
  field_simp

theorem flux (h : 0 < B) (F : Frame) (u : ℝ) :
    (frame F B).flux (u/B) = F.flux u := by
  rw [Frame.flux,extent h,Frame.flux,Count.flux,Count.flux]
  refine congrArg₂ (· - ·) (congrArg Neg.neg (scaled_pair _ _ _ _ _ (clip h F u))) ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [defect h]
  apply scaled_pair
  intro z
  rw [Count.dilation,Count.dilation,time h,← clip h F u z]
  field_simp

theorem correction (h : 0 < B) (F : Frame) (ω : Point 2 → ℝ) (z : Site) (u : ℝ) :
    (frame F B).correction (u/B) z (lengths B ω) = F.correction u z ω := by
  rw [Frame.correction,Frame.count,flux h,Frame.correction,Frame.count,lengths,position h]
  simp only [frame]
  have hi : F.t + log B + (ω (F.position z) - log B) = F.t + ω (F.position z) := by ring
  rw [hi]

end Unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
