module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cayley.Transform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Quadrant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Scale
import Mathlib.Tactic.Linarith

/-! Positive quadrant tests become exterior tests. Shrinking a
disk preserves exteriority, so the same construction gives an
open quadrant test at every smaller radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cayley

open Critical MeasureTheory Real Filter Set Matrix
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ s : ℝ} (d : Scalar.Law Q c Δ) {a : Test Q c}

def Far (a : Test Q c) := ∀ x ∈ tsupport ⇑a.f, 1 < height x

def Below (a : Test Q c) := ∀ x ∈ tsupport ⇑a.f, x 2 < 0

theorem negative (ha : a.Good (π/2)) : Below (a.turn d.tilts ha) := by
  intro x hx
  have hh := a.upper _ (a.rotated_support (θ := π/2) hx)
  simp [tiltMatrix_zero] at hh
  exact hh

theorem turnable (ha : Below a) : a.Good (-(π/2)) := by
  intro x hx
  simpa [tiltMatrix_zero] using ha x hx

theorem far (ha : Below a) : Far (transform d a) := by
  intro x hx
  exact (below ((transform d a).upper x hx)).mp (ha _ (support d a hx))

theorem low (ha : Far a) : Below (transform d a) := by
  intro x hx
  exact (outside ((transform d a).upper x hx)).mp (ha _ (support d a hx))

theorem scaled (s : ℝ) (x : Point 2) : height (s • x) = s^2 * height x := by
  simp only [square,Pi.smul_apply,smul_eq_mul,mul_pow,mul_add]

theorem resize_support (hs : 0 < s) {x : Point 2} (hx : x ∈ tsupport ⇑(a.resize d.scales hs).f) :
    s • x ∈ tsupport ⇑a.f := by
  refine closure_minimal (s := Function.support ⇑(a.resize d.scales hs).f)
    (t := (fun z => s • z) ⁻¹' tsupport ⇑a.f) ?_
    ((isClosed_tsupport ⇑a.f).preimage (continuous_id.const_smul s)) hx
  intro z hz
  apply subset_closure
  change a.f (s • z) ≠ 0
  exact fun he => hz (by
    change Disk.stretch Δ hs a.f z = 0
    rw [Disk.stretch_apply,he,mul_zero])

theorem farther (ha : Far a) (hs : s ∈ Ioc (0:ℝ) 1) : Far (a.resize d.scales hs.1) := by
  intro x hx
  have h := ha _ (resize_support d hs.1 hx)
  rw [scaled] at h
  have hm : s^2 ≤ 1 := by simpa using pow_le_pow_left₀ hs.1.le hs.2 2
  exact h.trans_le (mul_le_of_le_one_left (sq_nonneg _) hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cayley
