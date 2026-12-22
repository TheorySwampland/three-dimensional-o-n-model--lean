module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Product
public import NonzeroQFT.SpectralYukawaMeasure

/-! Undo the energy weighting in the product chart. Vanishing at infinity rules out any loss at zero energy, including for mass zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum

open Filter MeasureTheory QFTInfra.Foundation NonzeroQFT Set
open Critical.Rotation (EnergyPoint Plane)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinatePacketTransverse coordinatePacketTransverse_at_normal coordinateFieldMirror
    packetEnergyFourierKernel packetEnergyFourier)
open Pair (Mode profile axisPoint)
open scoped Topology InnerProductSpace ENNReal
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t s d : ℝ} {b : Mode}

open Complex (I)
variable {G : Point 2 → ℝ} {σ : Measure EnergyPoint}
variable {i : Fin 2} {r : ℝ} {y : Plane}
variable {M R : ℝ} {A : Set ℝ} {g : Plane → ℝ}

def shell (x : ℝ × Plane) : EnergyPoint := (yukawaEnergy x.1 x.2,x.2)
def inverseEnergy (x : ℝ × Plane) := ENNReal.ofReal (shell x).1⁻¹
def lifted (μ : Measure ℝ) := (μ.prod (volume : Measure Plane)).withDensity inverseEnergy

@[fun_prop] theorem continuous_shell : Continuous shell := by
  unfold shell yukawaEnergy
  fun_prop

@[fun_prop] theorem measurable_inverseEnergy : Measurable inverseEnergy := by
  unfold inverseEnergy
  fun_prop

theorem shell_chart {q : EnergyPoint} (hq : ‖q.2‖ ≤ q.1) : shell (chart q) = q := by
  dsimp [shell,chart,yukawaEnergy]
  rw [add_comm,mass_sq hq,Real.sqrt_sq ((norm_nonneg _).trans hq)]

theorem base_nonneg (σ : Measure EnergyPoint) : ∀ᵐ m ∂base σ, 0 ≤ m := by
  have ha : MeasurableSet {m : ℝ | ¬ 0 ≤ m} := measurableSet_Ici.compl
  rw [ae_iff,base_apply _ ha,
    weighted,Measure.map_apply continuous_chart.measurable
      (ha.prod disk_measurable)]
  have he : chart ⁻¹' ({m : ℝ | ¬ 0 ≤ m} ×ˢ disk) = ∅ := by
    ext q; simp [chart,mass_nonneg q]
  rw [he,measure_empty,mul_zero]

theorem Law.on_shell (h : Law G σ) (hr : Radial G)
    (hd : Tendsto (fun t => G (axisPoint t)) atTop (𝓝 0)) :
    (lifted (base σ)).map shell = σ := by
  have hc := h.light_cone hr
  have hp := h.positive hd
  have he (F : EnergyPoint → ℝ≥0∞) (hm : Measurable F) :
      (∫⁻ q, F q ∂(lifted (base σ)).map shell) = ∫⁻ q, F q ∂σ := by
    have hf : Measurable (fun x => F (shell x)) := hm.comp continuous_shell.measurable
    have hc' : Measurable (fun q => (inverseEnergy * fun x => F (shell x)) (chart q)) :=
      (measurable_inverseEnergy.mul hf).comp continuous_chart.measurable
    rw [lintegral_map hm continuous_shell.measurable,lifted,← h.product hr,
      lintegral_withDensity_eq_lintegral_mul _ measurable_inverseEnergy
        hf,weighted,
      lintegral_map (measurable_inverseEnergy.mul hf)
        continuous_chart.measurable,
      lintegral_withDensity_eq_lintegral_mul _ measurable_energyWeight
        hc']
    refine lintegral_congr_ae ?_
    filter_upwards [hc,hp] with q hq hu
    simp only [Pi.mul_apply,inverseEnergy,shell_chart hq,energyWeight,← mul_assoc,
      ← ENNReal.ofReal_mul hu.le,mul_inv_cancel₀ hu.ne',ENNReal.ofReal_one,one_mul]
  ext1 A hA
  simpa only [lintegral_indicator hA,setLIntegral_one] using
    he (A.indicator fun _ => (1:ℝ≥0∞)) (measurable_const.indicator hA)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum
end
