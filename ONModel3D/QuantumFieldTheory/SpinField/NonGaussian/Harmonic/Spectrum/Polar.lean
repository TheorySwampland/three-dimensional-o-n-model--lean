module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Shell
public import NonzeroQFT.SpectralYukawaTransverse

/-! The transverse integral is the Yukawa slice with positive depth as decay parameter. This also handles mass zero. -/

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

variable {G : Point 2 → ℝ} {σ : Measure EnergyPoint}

theorem polar (ht : 0 < t) (m : ℝ) :
    (∫ y : Plane, (yukawaEnergy m y)⁻¹ * Real.exp (-(t*yukawaEnergy m y))) =
      2 * Real.pi * (Real.exp (-(t*|m|)) / t) := by
  have he (y : Plane) : (yukawaEnergy m y)⁻¹ * Real.exp (-(t*yukawaEnergy m y)) =
      4 * Real.pi * yukawaSlice t m y := by
    rw [yukawaSlice,yukawaEnergy,add_comm (‖y‖^2),neg_mul,div_mul_eq_div_div,
      ← mul_div_assoc, mul_div_cancel₀ _ (by positivity : 4 * Real.pi ≠ 0),div_eq_mul_inv,
      mul_comm]
  simp_rw [he]
  rw [integral_const_mul,integral_yukawaSlice ht,neg_mul]
  ring

def density (t : ℝ) (x : ℝ × Plane) :=
  (shell x).1⁻¹ * Real.exp (-(t*(shell x).1))

theorem Law.density_integrable (h : Law G σ) (hr : Radial G)
    (hd : Tendsto (fun t => G (axisPoint t)) atTop (𝓝 0)) (ht : 0 < t) :
    Integrable (density t) ((base σ).prod volume) := by
  have hi := h.integrable ht
  rw [← h.on_shell hr hd,integrable_map_measure (by fun_prop)
    continuous_shell.measurable.aemeasurable,lifted,integrable_withDensity_iff
    measurable_inverseEnergy (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  have hp (x : ℝ × Plane) : 0 ≤ (shell x).1 := Real.sqrt_nonneg _
  unfold density
  simpa only [inverseEnergy,Function.comp_apply,ENNReal.toReal_ofReal
    (inv_nonneg.mpr (hp _)),mul_comm] using hi

theorem Law.depth (h : Law G σ) (hr : Radial G)
    (hd : Tendsto (fun t => G (axisPoint t)) atTop (𝓝 0)) (ht : 0 < t) :
    G (axisPoint t) = ∫ m, 2 * Real.pi * (Real.exp (-(t*m)) / t) ∂base σ := by
  have hi := h.density_integrable hr hd ht
  have hl := h.base_local hr
  rw [← h.laplace ht]
  conv_lhs => rw [← h.on_shell hr hd]
  rw [integral_map continuous_shell.measurable.aemeasurable (by fun_prop),lifted,
    integral_withDensity_eq_integral_toReal_smul measurable_inverseEnergy
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hp (x : ℝ × Plane) : 0 ≤ (shell x).1 := Real.sqrt_nonneg _
  simp only [inverseEnergy,ENNReal.toReal_ofReal (inv_nonneg.mpr (hp _)),smul_eq_mul]
  rw [show (fun x : ℝ × Plane => (shell x).1⁻¹ * Real.exp (-(t*(shell x).1))) = density t
      from rfl, integral_prod _ hi]
  refine integral_congr_ae ?_
  filter_upwards [base_nonneg σ] with m hm
  simpa only [abs_of_nonneg hm] using! polar ht m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum
end
