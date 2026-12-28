module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.Window

/-! At the exterior point the velocity is purely axial. The exact
trajectory runs from three quarters of the separation to three times
the separation and stays outside the fixed shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux

open Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Stress.Fixed (IsBoundedObservable IsCylinderProbe IsScalarProbe Observable
  prediction internalAverage internalAverage_dependsOn dependsOn_box_mono)
open Stress.Fixed.Gap (pairing)
open Stress.Fixed.Gap.Infinity
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Classical Topology ContDiff
open Critical
open Stress (Tensor)
open Stress.Fixed (contraction)
open Stress.Fixed.Gap.Visitor (pulse unitShell compact_unitShell)
open Stress.Fixed.Shell.Visitor (physical physical_local)
open QFTInfra.CFT
open Stress.Fixed.Gap.Visitor (traction)
open Stress.Fixed.Gap.Visitor.Global (window window_one window_zero scaled_compact
  scaled_smooth pulse_trace traction_scale off_shell)
open Shell.Flow (work stress Ready Physical)

variable {r L n k : ℕ} {X Y : Observable} {v : Site} {A C R M q : ℝ}
variable {Q : Point 2 → Tensor} {u : Point 2}
variable {ρ t : ℝ} {S : Finset (Point 2)} {G : Slots → ℝ → ℝ} {s : Slots}

def height (ρ t : ℝ) := 3*ρ/(4-3*t)

def point (ρ t : ℝ) : Point 2 := height ρ t • axis 2

theorem start (ρ : ℝ) : height ρ 0 = 3*ρ/4 := by simp [height]

theorem finish (ρ : ℝ) : height ρ 1 = 3*ρ := by unfold height; ring

theorem height_lower (hρ : 0 < ρ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    3*ρ/4 ≤ height ρ t :=
  div_le_div_of_nonneg_left (by positivity) (by linarith [ht.2]) (by linarith [ht.1])

theorem height_motion (_hρ : 0 < ρ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (height ρ) (ρ⁻¹ * height ρ t ^ 2) t := by
  have hp : 0 < 4-3*t := by linarith [ht.2]
  have hd := ((hasDerivAt_id' t).const_mul 3).const_sub 4
  refine ((hasDerivAt_const t (3*ρ)).div hd hp.ne').congr_deriv ?_
  unfold height
  field_simp
  ring

theorem trajectory (hρ : 0 < ρ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (point ρ) (velocity ρ (point ρ t)) t := by
  have hh := (show 0 < 3*ρ/4 by positivity).trans_le (height_lower hρ ht)
  refine ((height_motion hρ ht).smul_const (axis (d := 2) 2)).congr_deriv ?_
  rw [velocity,point,Stress.WardFlux.specialField,Stress.Geometry.radius_smul hh.le,
    Stress.WardFlux.Chart.radius_axis,mul_one,Pi.smul_apply,
    show axis (d := 2) 2 2 = 1 by simp [axis],smul_eq_mul,mul_one]
  rw [smul_smul,← sub_smul,show 2*height ρ t*height ρ t-height ρ t^2 = height ρ t^2 by ring,
    smul_smul]

theorem point_far (hρ : 120 < ρ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    90 < ‖point ρ t‖ := by
  have hh := height_lower (by linarith : 0 < ρ) ht
  have hv : 90 < height ρ t := by linarith
  have he : point ρ t 2 = height ρ t := by simp [point,axis]
  exact hv.trans_le ((le_abs_self _).trans (by rw [← he,← Real.norm_eq_abs]; exact norm_le_pi_norm ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux
