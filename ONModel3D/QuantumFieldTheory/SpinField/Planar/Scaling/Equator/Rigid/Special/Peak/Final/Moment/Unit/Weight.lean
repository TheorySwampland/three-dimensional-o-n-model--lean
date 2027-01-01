module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Unit.Read
import Mathlib.Tactic.FieldSimp

/-! The near-region symmetry and the first-order correction both persist in the moving chart. -/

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


open Source.Lattice (Window)

theorem weighted (h : 0 < B) (F : Frame) (w : Window) (ω g : Point 2 → ℝ)
    (J : Site → ℝ) (i : Fin 3) :
    readWeighted (frame F B) (window B w) (lengths B ω) (test B g) J i =
      B^2 * readWeighted F w ω g J i := by
  simp only [readWeighted,window,extent h,response h,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : (frame F B).position z i = F.position z i / B :=
    (eq_div_iff h.ne').mpr (by rw [mul_comm]; exact congrFun (position h F z) i)
  rw [Source.Insertion.coefficient,Source.Insertion.coefficient,time h,
    scaled_cut h,scaled_cut h,position h,hz]
  field_simp

theorem norm_position (h : 0 < B) (F : Frame) (z : Site) :
    ‖F.position z‖ = B * ‖(frame F B).position z‖ := by
  rw [← position h F z,norm_smul,Real.norm_eq_abs,abs_of_pos h]

theorem suitable (h : 0 < B) (c : Point 2) {J : Site → ℝ} (hj : Suitable F B c J) :
    Suitable (frame F B) 1 c J := by
  rcases hj with hw|hm
  · refine .inl ⟨hw.bound,?_⟩
    intro z y hz hy he
    apply hw.radial
    · rw [norm_position h, mul_div_assoc]
      rw [one_mul] at hz
      exact mul_le_mul_of_nonneg_left hz h.le
    · rw [norm_position h, mul_div_assoc]
      rw [one_mul] at hy
      exact mul_le_mul_of_nonneg_left hy h.le
    rw [← position h F z,← position h F y,Stress.Geometry.radius_smul h.le,
      Stress.Geometry.radius_smul h.le,he]
  refine .inr fun z => ?_
  have hi := hm z
  rw [norm_position h, mul_div_mul_left _ _ h.ne'] at hi
  rwa [one_mul]

end Unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
