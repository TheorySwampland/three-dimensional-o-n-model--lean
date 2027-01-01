module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Edge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Put the true lattice frame and both cutoffs in the same moving length unit. -/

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


def frame (F : Frame) (B : ℝ) : Frame :=
  ⟨F.ν,F.t+log B,F.ρ/B,B^3 • F.A,B^4 • F.V⟩

def lengths (B : ℝ) (ω : Point 2 → ℝ) (x : Point 2) := ω (B • x) - log B

def ratio (F : Frame) (B : ℝ) := amp F.ν F.t / amp F.ν (F.t+log B)

def pull (F : Frame) (B : ℝ) (f : Point 2 → ℝ) (x : Point 2) :=
  B^3 / ratio F B * f (B • x)

theorem ratio_pos (F : Frame) (B : ℝ) : 0 < ratio F B :=
  div_pos (amp_pos ..) (amp_pos ..)

theorem time (h : 0 < B) (F : Frame) : exp (frame F B).t = exp F.t * B := by
  rw [frame,exp_add,exp_log h]

theorem position (h : 0 < B) (F : Frame) (z : Site) :
    B • (frame F B).position z = F.position z := by
  funext i
  change B*((z i:ℝ) / exp (frame F B).t) = (z i:ℝ)/exp F.t
  rw [time h]
  field_simp

theorem extent (h : 0 < B) (F : Frame) (u : ℝ) :
    (frame F B).extent (u/B) = F.extent u := by
  rw [Frame.extent,Frame.extent,time h,div_mul_eq_mul_div,
    ← mul_assoc, mul_div_cancel_right₀ _ h.ne']

theorem scaled_cut (h : 0 < B) (u : ℝ) (x : Point 2) :
    cut (u/B) x = cut u (B • x) := by
  rw [Insertion.cut,Insertion.cut,Stress.Geometry.radius_smul h.le,mul_pow,div_pow,
    ← mul_div_assoc,div_div_eq_mul_div]
  simp only [mul_comm]

theorem source (h : 0 < B) (F : Frame) (ω : Point 2 → ℝ) (r : ℝ) :
    (frame F B).source (cut (r/B)) (lengths B ω) =
      pull F B (F.source (cut r) ω) := by
  funext x
  rw [Frame.source,scaled_cut h,pull,Frame.source,gain,gain,log_exp,log_exp,lengths]
  change _ * (_ * (amp F.ν (F.t + log B) / amp F.ν (F.t + log B + _))) = _
  rw [show F.t + log B + (ω (B • x)-log B) = F.t+ω (B • x) by ring,exp_sub,exp_log h,ratio]
  have ha := amp_pos F.ν F.t
  have hb := amp_pos F.ν (F.t+log B)
  have hc := amp_pos F.ν (F.t+ω (B • x))
  field_simp

end Unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
