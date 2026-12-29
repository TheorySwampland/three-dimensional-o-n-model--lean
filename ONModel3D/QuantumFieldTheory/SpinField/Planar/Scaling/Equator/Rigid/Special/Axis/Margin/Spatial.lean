module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Energy
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Smooth spatial probes concentrating on the time axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Filter MeasureTheory Set
open Critical.Rotation (EnergyPoint Plane)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (packetEnergyFourierKernel)
open scoped ContDiff Topology

def spatialBump (n : ℕ) : ContDiffBump (0 : Plane) :=
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  ⟨r / 2, r, half_pos hr, half_lt_self hr⟩

def spatialWindow (n : ℕ) : Plane → ℝ := (spatialBump n).normed volume

theorem spatialWindow_smooth (n : ℕ) : ContDiff ℝ ∞ (spatialWindow n) :=
  (spatialBump n).contDiff_normed

theorem spatialWindow_compact (n : ℕ) : HasCompactSupport (spatialWindow n) :=
  (spatialBump n).hasCompactSupport_normed

theorem spatialWindow_nonneg (n : ℕ) (y : Plane) : 0 ≤ spatialWindow n y :=
  (spatialBump n).nonneg_normed y

theorem spatialWindow_mass (n : ℕ) : (∫ y, spatialWindow n y) = 1 :=
  (spatialBump n).integral_normed

private theorem spatialBump_shrinks : Tendsto (fun n => (spatialBump n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem spatialWindow_shrinks (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, tsupport (spatialWindow n) ⊆ Metric.ball 0 ε := by
  filter_upwards [spatialBump_shrinks.eventually (gt_mem_nhds hε)] with n hn
  rw [spatialWindow, (spatialBump n).tsupport_normed_eq]
  exact Metric.closedBall_subset_ball hn

def spatialFactor (n : ℕ) (z : EnergyPoint) : ℂ :=
  ∫ y, spatialWindow n y • packetEnergyFourierKernel 0 y z

theorem norm_spatialFactor_le (n : ℕ) (z : EnergyPoint) : ‖spatialFactor n z‖ ≤ 1 := by
  rw [spatialFactor, ← spatialWindow_mass n]
  refine norm_integral_le_of_norm_le (spatialBump n).integrable_normed (.of_forall fun y => ?_)
  rw [norm_smul, Real.norm_of_nonneg (spatialWindow_nonneg n y),
    NonGaussian.Harmonic.Spectrum.kernel_norm, zero_mul, neg_zero, Real.exp_zero, mul_one]

theorem measurable_spatialFactor (n : ℕ) : Measurable (spatialFactor n) := by
  have h : Continuous (fun (p : EnergyPoint × Plane) =>
      spatialWindow n p.2 • packetEnergyFourierKernel 0 p.2 p.1) := by
    apply ((spatialWindow_smooth n).continuous.comp continuous_snd).smul
    unfold packetEnergyFourierKernel
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem spatialFactor_tendsto (z : EnergyPoint) :
    Tendsto (fun n => spatialFactor n z) atTop (𝓝 1) := by
  have hk : Continuous (fun y : Plane => packetEnergyFourierKernel 0 (-y) z) := by
    unfold packetEnergyFourierKernel
    fun_prop
  have h := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := (volume : Measure Plane)) spatialBump_shrinks hk 0
  simpa [convolution_def, spatialFactor, spatialWindow, packetEnergyFourierKernel] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
