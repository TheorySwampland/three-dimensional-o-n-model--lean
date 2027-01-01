module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Unit.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Definition
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Rescale the directional reading before estimating its spatial tail. -/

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

def window (B : ℝ) (w : Window) : Window :=
  ⟨w.u/B,w.v/B,w.a/B,w.L/B,w.f/B⟩

def test (B : ℝ) (g : Point 2 → ℝ) (x : Point 2) := g (B • x)

theorem path (B : ℝ) (ω g : Point 2 → ℝ) (t : ℝ) :
    lengths B ω + t • test B g = lengths B (ω + t • g) := by
  funext x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,lengths,test]
  ring

theorem response (h : 0 < B) (F : Frame) (ω g : Point 2 → ℝ) (u v R : ℝ) (z : Site) :
    (frame F B).response (u/B) (v/B) z (cut (R/B)) (lengths B ω) (test B g) =
      B^6 * F.response u v z (cut R) ω g := by
  unfold Frame.response
  simp only [path,source h,paired h,deriv_const_mul_field]

theorem reading (h : 0 < B) (F : Frame) (w : Window) (ω g : Point 2 → ℝ) (i : Fin 3) :
    read (frame F B) (window B w) (lengths B ω) (test B g) i =
      B^2 * read F w ω g i := by
  simp only [read,window,extent h,response h,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : (frame F B).position z i = F.position z i / B :=
    (eq_div_iff h.ne').mpr (by rw [mul_comm]; exact congrFun (position h F z) i)
  rw [Source.Insertion.coefficient,Source.Insertion.coefficient,time h,
    scaled_cut h,scaled_cut h,position h,hz]
  field_simp

end Unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
