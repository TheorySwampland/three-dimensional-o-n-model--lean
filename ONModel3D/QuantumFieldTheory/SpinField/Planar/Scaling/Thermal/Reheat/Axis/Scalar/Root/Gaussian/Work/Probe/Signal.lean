module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Marked.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Probe.Unit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Marked.Signal

/-! A radial thermal signal and its infinitesimal rigid variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain.Marked

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Chain
open QFTInfra.Foundation Matrix MeasureTheory
open Critical hiding amplitude
open NonGaussian Scaling Filter
open Response (mesh mesh_val)
open scoped ContDiff Topology
open Stress.Fixed.Construction.Mesh.Chain.Variation
open Stress.Fixed.Construction.Mesh.Chain.Marked (radial span span_pos height amplitude radial_profile included
  probePlan external coordinate window_eval profile_eval path_initial angle_room first_mark)

variable {β : ℝ}
variable {ν : Grid.Law} {z : Spacing → Spacing} {n r : ℕ} {h : ℝ}

theorem weight_eq (hν : Row β ν) (hn : 0 < n) (hh : 0 < h)
    (g : StatisticalMechanics.PhaseDiagram.SpinGroup 3) (v : Site) (x : Point 2) :
    radial.weight ν 4 (span n h) g (height ν z n h) ((n : ℝ) • x) none v =
      h ^ 4 * (mesh n).val ^ 3 * (z (mesh n)).val *
        Response.Probe.profile (mesh n) h (position (mesh n) v - x) := by
  rw [Grid.Window.weight, height_identity hν hn hh, profile_eval]
  simp only [radial_profile, coordinate hn hh, window_eval]
  rw [integral_const_mul, amplitude]
  field_simp

theorem signal_eq (hν : Row β ν) (hn : 0 < n) (hh : 0 < h)
    (hℓ : 4 ≤ span n h) (g : StatisticalMechanics.PhaseDiagram.SpinGroup 3) (x : Point 2)
    (hr : ‖(n : ℝ) • x‖ + span n h / 2 ≤ r) :
    radial.channel ν r 4 (span n h) g (height ν z n h) ((n : ℝ) • x) none 0 =
      h ^ 4 • Response.Probe.signal z (mesh n) h x := by
  funext σ
  rw [radial.channel_eq_tsum (included le_rfl hℓ hr), Pi.smul_apply, smul_eq_mul,
    Response.Probe.signal, Response.Probe.sample, ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [weight_eq hν hn hh]
  ring!

theorem signal_shift (hν : Row β ν) (hn : 0 < n) (hh : 0 < h)
    (hℓ : 4 ≤ span n h) (a : Chain.Label) (x : Point 2) (j : Fin 2) (t : ℝ)
    (hr : ‖(n : ℝ) • pose 1 a t x‖ + span n h / 2 ≤ r) :
    (probePlan ν n r).signal ((external ν z n h x j).shift a t) =
      if j = 0 then h ^ 4 • Response.Probe.signal z (mesh n) h (pose 1 a t x) else 0 := by
  by_cases hj : j = 0
  · simp only [probePlan, Channel.shift, external, Plan.signal, Plan.center, zero_add,
      hj, ↓reduceIte]
    exact signal_eq hν hn hh hℓ (spin a t * 1) (pose 1 a t x) hr
  funext σ
  simp [probePlan, Channel.shift, external, Plan.signal, hj, Grid.Window.channel, Signal.field,
    Grid.Window.weight]

theorem signal_initial (hν : Row β ν) (hn : 0 < n) (hh : 0 < h)
    (hℓ : 4 ≤ span n h) (x : Point 2) (j : Fin 2)
    (hr : ‖(n : ℝ) • x‖ + span n h / 2 ≤ r) :
    (probePlan ν n r).signal (external ν z n h x j) =
      if j = 0 then h ^ 4 • Response.Probe.signal z (mesh n) h x else 0 := by
  simpa only [Channel.shift_zero, pose_zero] using
    signal_shift (z := z) hν hn hh hℓ (0,0) x j 0
      (r := r) (by rwa [pose_zero])

theorem first_initial (hν : Row β ν) (hn : 0 < n) (hh : 0 < h)
    (hℓ : 4 ≤ span n h) (x : Point 2) (j : Fin 2) (a : Chain.Label)
    (hr : ‖(n : ℝ) • x‖ + span n h / 2 < r) (σ : SpinConfiguration 2) :
    (probePlan ν n r).first (external ν z n h x j) a σ =
      ∑ b, value (globalProbe x b) (Chain.probe a) *
        (if j = 0 then h ^ 4 • Response.Probe.moving z (mesh n) h x b else (0 : Observable)) σ := by

  have hd := path_initial (probePlan ν n r) (C := external ν z n h x j) (span_pos hn hh) a σ
  have eq : (fun t => (probePlan ν n r).signal ((external ν z n h x j).shift a t) σ) =ᶠ[𝓝 0]
      fun t => (if j = 0 then h ^ 4 • Response.Probe.signal z (mesh n) h (pose 1 a t x)
        else (0 : Observable)) σ := by
    filter_upwards [angle_room a x hr] with t hu
    exact congrFun (signal_shift (z := z) hν hn hh hℓ a x j t hu.le) σ
  exact hd.deriv.symm.trans (eq.deriv_eq.trans (first_mark z n h x j a σ).deriv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain.Marked
end
