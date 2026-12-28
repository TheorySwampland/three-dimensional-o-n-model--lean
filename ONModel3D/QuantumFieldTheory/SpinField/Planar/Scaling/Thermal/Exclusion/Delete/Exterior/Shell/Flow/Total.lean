module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Clock

/-! Use an auxiliary cutoff well outside the stress shell so that
the spatial chart extends to the whole space. This cutoff changes no
positions on the shell and keeps the extended map fixed at infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow

open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.WardFlux
open Matrix Filter
open scoped Classical Topology ContDiff

variable {x y w : Point 2} {s t ρ : ℝ} {j : Fin 3}

def cap : ContDiffBump (0 : Point 2) := ⟨80,90,by norm_num,by norm_num⟩

def parameter (s : ℝ) (x : Point 2) := s * base x * cap x

def total (s : ℝ) : Point 2 → Point 2 := change 2 (parameter s)

def divisor (s : ℝ) (x : Point 2) := Chart.den 2 (parameter s x) x

theorem parameter_inside (hx : ‖x‖ ≤ 80) (s : ℝ) :
    parameter s x = s * base x := by
  have hc : x ∈ Metric.closedBall 0 cap.rIn := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hx
  rw [parameter,cap.one_of_mem_closedBall hc,mul_one]

theorem parameter_outside (hx : 90 ≤ ‖x‖) (s : ℝ) : parameter s x = 0 := by
  have hc : cap.rOut ≤ dist x 0 := by rw [dist_zero_right]; exact hx
  rw [parameter,cap.zero_of_le_dist hc,mul_zero]

theorem agreement (hx : x ∈ region (Point 2)) (ρ t : ℝ) :
    total (t*ρ⁻¹) =ᶠ[𝓝 x] chart ρ t := by
  filter_upwards [(continuous_norm.tendsto x).eventually_lt_const
    (show ‖x‖ < 80 by linarith only [hx.2] )] with y hy
  change Chart.move 2 (parameter _ y) y = Chart.move 2 (clock _ _ y) y
  rw [parameter_inside hy.le,clock]

theorem fixed (hx : 90 ≤ ‖x‖) (s : ℝ) : total s x = x := by
  rw [total,change,parameter_outside hx,Chart.move_zero]

theorem outer_fixed (hx : 90 < ‖x‖) (s : ℝ) : total s =ᶠ[𝓝 x] id :=
  ((continuous_norm.tendsto x).eventually_const_lt hx).mono fun _ hy => fixed hy.le s

theorem total_zero : total 0 = id := by
  funext x
  simp [total,change,parameter,Chart.move_zero]

theorem parameter_smooth : ContDiff ℝ ∞ (Function.uncurry parameter) :=
  (contDiff_fst.mul (base_smooth.comp contDiff_snd)).mul (cap.contDiff.comp contDiff_snd)

theorem divisor_smooth : ContDiff ℝ ∞ (Function.uncurry divisor) := by
  have hr : ContDiff ℝ ∞ (fun x : Point 2 => radius x^2) :=
    StressTensor.Charge.Window.radius_square_smooth
  exact (contDiff_const.sub ((contDiff_const.mul parameter_smooth).mul
    ((contDiff_apply ℝ (fun _ => ℝ) (2:Fin 3)).comp contDiff_snd))).add
      ((parameter_smooth.pow 2).mul (hr.comp contDiff_snd))

theorem total_smooth (hd : 0 < divisor s x) :
    ContDiffAt ℝ ∞ (Function.uncurry total) (s,x) := by
  have hr : ContDiff ℝ ∞ (fun x : Point 2 => radius x^2) :=
    StressTensor.Charge.Window.radius_square_smooth
  have hv : ContDiff ℝ ∞ (fun z : ℝ × Point 2 =>
      z.2 - (parameter z.1 z.2 * radius z.2^2) • axis (d := 2) 2) :=
    contDiff_snd.sub ((parameter_smooth.mul (hr.comp contDiff_snd)).smul contDiff_const)
  exact (divisor_smooth.contDiffAt.inv (show Function.uncurry divisor (s,x) ≠ 0 from hd.ne')).smul hv.contDiffAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow
