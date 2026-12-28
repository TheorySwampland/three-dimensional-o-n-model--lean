module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Global.Scale

/-! Express the physical flux of a large radial cutoff as the fourth
power of its radius times the integral over the unit shell. This uses
only the pointwise tracelessness of the distant stress. -/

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

def density (Q : Point 2 → Tensor) (g : RealTest) (x : Point 2) :=
  contraction (Q x) (traction g 2 x)

theorem pulse_value (h : stress Q) (u : Point 2) (hr : 0 < R) :
    density Q (window 0 hr) (R • u) = R * wave Q R u := by
  rw [density,wave,traction_scale hr,pulse_trace,Flow.contraction_smul]
  have hs (B : Tensor) (r : ℝ) (hB : B.trace = 0) (A : Tensor) :
      contraction B (A + r • (1 : Tensor)) = contraction B A := by
    rw [← sub_neg_eq_add,← neg_smul,
      Stress.Fixed.contraction_trace_adjustment,hB,mul_zero,sub_zero]
  rw [hs _ _ (h _).2]

theorem window_flux (h : stress Q) (hr : 0 < R) :
    (∫ x, density Q (window 0 hr) x) = R^4 * ∫ u in unitShell, wave Q R u := by
  let F := fun u => R^3 * density Q (window 0 hr) (R • u)
  have hz (u : Point 2) (hu : u ∉ unitShell) : F u = 0 := by
    unfold F
    simp [density,off_shell hr 2 hu,contraction]
  rw [Stress.WardFlux.integral_scale_shift _ 0 hr,← integral_const_mul]
  simp only [zero_add]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm.trans ?_
  apply setIntegral_congr_fun compact_unitShell.measurableSet
  intro u _
  unfold F
  rw [pulse_value h u hr]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux
