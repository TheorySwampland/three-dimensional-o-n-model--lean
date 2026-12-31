module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cayley.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cayley.Curve
import Mathlib.Tactic.FinCases

/-! Undo the quarter rotation in both entries of the reflection
form. The radii then enter through opposite dilations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cayley

open Critical Critical.Interaction MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Collision.Mirror (point_apply reflect reflect_apply)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Cap.Scalar (Test Quadrant)
open scoped Matrix

variable {Q : FieldLaw 2} {c Δ s t : ℝ} (d : Scalar.Law Q c Δ)
    (a b : Quadrant Q c) (F : ℝ → ℝ → ℂ)

theorem exchange (x : Point 2) :
    tiltMatrix (π/2) *ᵥ Collision.Mirror.point 0 x = flip (tiltMatrix (π/2) *ᵥ x) := by
  ext i
  fin_cases i
  · change (tiltMatrix (π/2) *ᵥ Collision.Mirror.point 0 x) 0 = flip _ 0
    simp [flip_zero,tiltMatrix_zero,point_apply]
  · change (tiltMatrix (π/2) *ᵥ Collision.Mirror.point 0 x) 1 = flip _ 1
    simp [flip_one,tiltMatrix_one,point_apply]
  change (tiltMatrix (π/2) *ᵥ Collision.Mirror.point 0 x) 2 = flip _ 2
  simp [flip_two,tiltMatrix_two,point_apply]

theorem plain (hs : s ∈ Ioc (0:ℝ) 1) (w : Field 2) :
    Level.value c (curve d a s).val.f w =
      Level.value c (tilted d a hs.1).f (tiltField (-(π/2)) w) := by
  rw [curve_eq d a hs,← Scalar.Test.rotated_value]
  rfl

theorem reflected (hs : s ∈ Ioc (0:ℝ) 1) (w : Field 2) :
    Level.value c (curve d a s).val.f (zeroMirror w) =
      Level.value c (transform d (radial d ((original d a).resize d.scales hs.1))).f
        (tiltField (-(π/2)) w) := by
  let z := transform d (radial d ((original d a).resize d.scales hs.1))
  have he : reflect 0 (curve d a s).val.f = z.rotated (-(π/2)) := by
    refine SchwartzMap.ext fun x => ?_
    rw [reflect_apply,curve_eq d a hs]
    change (tilted d a hs.1).f (tiltMatrix (- -(π/2)) *ᵥ Collision.Mirror.point 0 x) =
      z.f (tiltMatrix (- -(π/2)) *ᵥ x)
    rw [neg_neg,exchange]
    exact flip_value d _ _
  rw [← Scalar.Test.rotated_value]
  change c*zeroMirror w (componentTest 0 (curve d a s).val.f) = c*w (componentTest 0 (z.rotated _))
  exact congrArg (c * ·) ((zeroMirror_component w 0 _).trans (congrArg (fun f => w (componentTest 0 f)) he))

def pairing (Q : FieldLaw 2) (c : ℝ) (F : ℝ → ℝ → ℂ) (f g : RealTest) :=
  ∫ w, F (Level.value c f (zeroMirror w)) (Level.value c g w) ∂Q.toMeasure

theorem opposite (hs : s ∈ Ioc (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1)
    (hf : Measurable (Function.uncurry F)) :
    pairing Q c F (curve d a s).val.f (curve d b t).val.f =
    joint Q c F ((radial d (original d a)).resize d.scales (inv_pos.mpr hs.1)).f
      ((original d b).resize d.scales ht.1).f := by
  rw [← radial_resize d _ hs.1,← joint_invert d _ _ F hf]
  let f := (transform d (radial d ((original d a).resize d.scales hs.1))).f
  let g := (tilted d b ht.1).f
  have he := (d.tilts (-(π/2))).integral_comp (tiltField (-(π/2))).measurableEmbedding
    (fun w => F (Level.value c f w) (Level.value c g w))
  exact (integral_congr_ae (.of_forall fun w =>
    congrArg₂ F (reflected d a hs w) (plain d b ht w))).trans he

theorem middle (hs : s ∈ Ioc (0:ℝ) 1) (hf : Measurable (Function.uncurry F)) :
    pairing Q c F (curve d a s).val.f (curve d b s).val.f =
    pairing Q c F (curve d a 1).val.f (curve d b (s*s)).val.f := by
  have ht : s*s ∈ Ioc (0:ℝ) 1 :=
    ⟨mul_pos hs.1 hs.1,(mul_le_of_le_one_right hs.1.le hs.2).trans hs.2⟩
  rw [opposite d a b F hs hs hf,opposite d a b F ⟨one_pos,le_rfl⟩ ht hf,
    ← joint_resize d _ _ F hs.1,resize_twice d,resize_twice d]
  simp only [inv_mul_cancel₀ hs.1.ne',inv_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cayley
