module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Hemisphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Inversion.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Prism.Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The part outside four times the disk radius about the pole is
turned into a region separated from the upper half plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Focus

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Planar.Recovery.Plane.Footprint (planeLift)
open Disk (pole circle_pos turn factor turn_radius factor_pos centre_pos)
open Inversion (denominator denominator_pos density density_eq)
open scoped Topology ContDiff

variable {R Δ d A : ℝ} {x : Point 2} {F : Point 2 → ℝ}

def source (R d : ℝ) (F : Point 2 → ℝ) :=
  density (pole R) (sqrt 2 * R) d F

def Outside (R : ℝ) (F : Point 2 → ℝ) : Prop :=
  ∀ y ∈ future, F y ≠ 0 → 4*R ≤ radius (y - planeLift (pole R))

theorem gap (hR : 0 < R) (h : Outside R F) (hx : x ∈ future) (he : source R d F x ≠ 0) :
    x 2 ≤ -(R/2) := by
  have hb := circle_pos hR
  have hf : F (turn (pole R) (sqrt 2*R) x) ≠ 0 := by
    intro hz
    apply he
    rw [source,density_eq _ _ _ _ _ hx,hz,mul_zero]
  have hh := h _ (Disk.turn_future (pole R) hb hx) hf
  rw [turn_radius _ hb hx,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    le_div_iff₀ (centre_pos _ hx)] at hh
  have hm := (norm_le_pi_norm (x-planeLift (pole R)) 2).trans (Collision.norm_le_radius _)
  change ‖x 2 - -R‖ ≤ _ at hm
  rw [Real.norm_eq_abs] at hm
  have hu : radius (x-planeLift (pole R)) ≤ R/2 := by
    apply le_of_mul_le_mul_left _ hR
    linarith only [hh]
  linarith only [(le_abs_self _).trans hm,hu]

theorem upper (hR : 0 < R) (hd : 0 ≤ d) (h : Upper d A F) (hA : 0 ≤ A) :
    Upper d (A * Inversion.increase (pole R) (sqrt 2*R) d) (source R d F) :=
  Inversion.upper _ (circle_pos hR) hd h hA

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Focus
