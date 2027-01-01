module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Line.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Triple.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pose.Disk
import Mathlib.Tactic.Positivity

/-! A product of three stabilizing inversions pulls back a test by the line reflection. Its action on every concentric chart is independent of the chart radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Line

open Set Metric Critical Critical.Interaction
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Planar.Recovery.Plane.Footprint (planeLift)
open Disk (factor)
open Stress (reflection)
open Stress.Geometry (interaction_radius radius_sq reflection_apply reflection_symm reflection_orthogonal)
open scoped Matrix

variable {w p q n : ℂ} {r t b a : ℝ} {x : Point 2}

open Scalar (Test)
open Pose (near)

variable {Q : FieldLaw 2} {c Δ : ℝ} (d : Scalar.Law Q c Δ)

def test (w n : ℂ) (hb : 0 < b) (a : Test Q c) :=
  ((a.circle d (first w n b) (left hb)).circle d (second w n b) (right hb)).circle d
    (first w n b) (left hb)

theorem evaluate (w : ℂ) (hn : ‖n‖ = 1) (hb : 0 < b) (a : Test Q c) (x : Point 2) :
    (test d w n hb a).f x = a.f (mirror w n x) := by
  by_cases hx : x ∈ future
  · have hy := Disk.turn_future (first w n b) (left hb) hx
    have hz := Disk.turn_future (second w n b) (right hb) hy
    have hf := (Disk.factor_pos (first w n b) (left hb) hx).le
    have hg := (Disk.factor_pos (second w n b) (right hb) hy).le
    have hh := (Disk.factor_pos (first w n b) (left hb) hz).le
    obtain ⟨h₁,h₂⟩ := action hn hb w hx
    rw [test,Triple.evaluate,Triple.evaluate,Triple.evaluate,h₂,← mul_assoc,← mul_assoc,
      ← Real.mul_rpow hf hg,← Real.mul_rpow (mul_nonneg hf hg) hh]
    have hs {f g h : ℝ} (he : h*g*f = 1) : f*g*h = 1 := by
      rw [mul_comm _ f,mul_comm h g,← mul_assoc] at he
      exact he
    rw [hs h₁,Real.one_rpow,one_mul]
  have hu (j : Test Q c) {z : Point 2} (h : z ∉ future) : j.f z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h' => h (j.upper _ h')
  rw [hu _ hx,hu a]
  change ¬0 < mirror w n x 0
  rwa [time hn]

theorem center (hn : ‖n‖ = 1) (hb : 0 < b) (a : Test Q c) (x : Point 2) :
    (test d 0 n hb a).f x = a.f ((matrix n)ᵀ *ᵥ x) := by
  rw [evaluate d _ hn hb,zero]

theorem chart (w : ℂ) (hn : ‖n‖ = 1) (hb : 0 < b) (hr : 0 < r)
    (a : Test Q c) (x : Point 2) :
    (near d w hr (test d w n hb a)).f x = (near d w hr a).f ((matrix n)ᵀ *ᵥ x) := by
  change Disk.stretch Δ hr (Relocate.shift w (test d w n hb a).f) x =
    Disk.stretch Δ hr (Relocate.shift w a.f) ((matrix n)ᵀ *ᵥ x)
  rw [Disk.stretch_apply,Disk.stretch_apply,Relocate.shift_apply,Relocate.shift_apply,evaluate d _ hn hb,mirror,add_sub_cancel_right,Matrix.mulVec_smul]

theorem fixed {Y : Type*} (A : Test Q c → Y) (hb : 0 < b)
    (h : ∀ (z : ℂ) {v : ℝ} (hv : 0 < v), v^2+b^2 = ‖z-w‖^2 →
      ∀ a, A (a.circle d z hv) = A a) (hn : ‖n‖ = 1) (a : Test Q c) :
    A (test d w n hb a) = A a := by
  rw [test,h _ (left hb) (first_meet hn w b),h _ (right hb) (second_meet hn w b),
    h _ (left hb) (first_meet hn w b)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Line
end
