module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Angles
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Shift
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! After a spatial translation, a full negative quarter turn of
a compact future source is again in the future. It starts a path
in the positive quadrant, ending back at the original source. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar.Test

open Critical Filter Real Set MeasureTheory
open Planar.Recovery.Plane.Footprint (planeLift)
open QFTInfra.Foundation (Point)
open scoped Topology Matrix

variable {Q : FieldLaw 2} {c Δ θ s : ℝ} (a : Test Q c)
    (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (hc : Stress.ConformalLaw Q Δ)

theorem far : ∃ w : ℂ, 0 < w.im ∧ (a.offset hc w).Good (-(π/2)) := by
  obtain ⟨B,hB⟩ := (IsCompact.image a.support (continuous_apply 2)).bddAbove
  let w := (max 0 B + 1 : ℝ) * Complex.I
  have hw : w.im = max 0 B + 1 := by simp [w]
  refine ⟨w,by rw [hw]; linarith only [le_max_left (0:ℝ) B],fun x hx => ?_⟩
  have hn : (x + planeLift w) 2 ≤ B := hB ⟨_,a.shifted_support hx,rfl⟩
  change x 2 + w.im ≤ B at hn
  rw [hw] at hn
  simp only [tiltMatrix_zero,cos_neg,cos_pi_div_two,sin_neg,sin_pi_div_two,zero_mul]
  linarith only [hn,le_max_right (0:ℝ) B]

theorem upright (h : a.Good (-(π/2))) : (a.turn ht h).Good (π/2) := by
  intro x hx
  have hs := a.upper _ (a.rotated_support (θ := -(π/2)) hx)
  rwa [neg_neg] at hs

theorem join (h : a.Good s) (h' : a.Good (θ+s)) : (a.turn ht h).Good θ := by
  intro x hx
  have he := h' _ (a.rotated_support (θ := s) hx)
  rwa [tiltMatrix_tilt,add_neg_cancel_right] at he

theorem nearby (h : a.Good θ) : ∀ᶠ s in 𝓝 (0:ℝ), a.Good (θ+s) := by
  refine IsCompact.eventually_forall_of_forall_eventually
    (P := fun s x => 0 < (tiltMatrix (θ+s) *ᵥ x) 0) a.support ?_
  intro x hx
  simp only [tiltMatrix_zero]
  have hv : Continuous (fun z : ℝ × Point 2 =>
    cos (θ+z.1) * z.2 0 + sin (θ+z.1) * z.2 2) := by fun_prop
  exact hv.continuousAt.eventually_const_lt (by simpa [tiltMatrix_zero] using h x hx)

theorem move_right {w : ℂ} (hw : 0 < w.im) (h : a.Good (π/2)) :
    (a.offset hc (-w)).Good (π/2) := by
  intro x hx
  have he := h _ (a.shifted_support (w := -w) hx)
  simp [tiltMatrix_zero,planeLift] at he ⊢
  exact hw.trans he

theorem back (h : a.Good (-(π/2))) :
    ((a.turn ht h).turn ht (a.upright ht h)).wave = a.wave := by
  refine expVector_congr _ _ (.of_eq (funext fun y => ?_))
  change Level.value c ((a.turn ht h).rotated (π/2)) y = _
  rw [rotated_value]
  change Level.value c (a.rotated (-(π/2))) _ = _
  rw [rotated_value,tiltField_add,neg_add_cancel,tiltField_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar.Test
