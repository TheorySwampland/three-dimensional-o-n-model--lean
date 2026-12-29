module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Translation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The joint spectral measure of the reflected image of an L² vector. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical MeasureTheory Filter QFTInfra.Foundation
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law energy)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (packetEnergyFourier packetEnergyFourierKernel packetEnergyFourier_injective)

variable {σ : Measure EnergyPoint}

@[expose] def vectorSpectrum (X : Lp ℂ 2 σ) : FiniteMeasure EnergyPoint :=
  ⟨σ.withDensity (fun z => ENNReal.ofReal (‖X z‖ ^ 2)),
    isFiniteMeasure_withDensity_ofReal ((Lp.memLp X).integrable_norm_pow two_ne_zero).hasFiniteIntegral⟩

private theorem vectorDensity_meas (X : Lp ℂ 2 σ) :
    AEMeasurable (fun z => ENNReal.ofReal (‖X z‖ ^ 2)) σ :=
  ((Lp.aestronglyMeasurable X).norm.pow 2).aemeasurable.ennreal_ofReal

theorem vectorSpectrum_integrable (X : Lp ℂ 2 σ) :
    Integrable Prod.fst (vectorSpectrum X).toMeasure ↔ Integrable (fun z => z.1 * ‖X z‖ ^ 2) σ := by
  change Integrable Prod.fst (σ.withDensity (fun z => ENNReal.ofReal (‖X z‖ ^ 2))) ↔ _
  rw [integrable_withDensity_iff_integrable_smul₀' (vectorDensity_meas X)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]

theorem vectorSpectrum_energy (X : Lp ℂ 2 σ) :
    (∫ z, z.1 ∂(vectorSpectrum X).toMeasure) = ∫ z, z.1 * ‖X z‖ ^ 2 ∂σ := by
  change (∫ z, z.1 ∂σ.withDensity (fun z => ENNReal.ofReal (‖X z‖ ^ 2))) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ (vectorDensity_meas X)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]

variable {G : Point 2 → ℝ} {M : MomentFamily 2} {K : Rotation.Kernel 2} {c : ℝ}
    {hr : Rotation.JointMirrors M} (hσ : Law G σ) (hd : Rotation.ChartDensity M K)
    (J : Lp ℂ 2 σ →ₗᵢ[ℂ] (hr.axis 0).gram.Space)
    (hJ : ∀ z, J (Embedding.packet hσ z) = Embedding.spin (hr.axis 0) c z)

include hσ hd hJ

theorem vectorSpectrum_represents (X : Lp ℂ 2 σ) :
    Packet.Represents (hr.axis 0) (J X) (vectorSpectrum X) := by
  refine ⟨(withDensity_absolutelyContinuous _ _).ae_le (energy hσ.cone), ?_⟩
  intro t ht y
  rw [packetEnergyFourier, Rotation.coefficient, orbit_intertwines hσ (hr := hr) hd J hJ ht y,
    LinearIsometry.inner_map_map, L2.inner_def]
  change (∫ z, packetEnergyFourierKernel t y z ∂σ.withDensity (fun z => ENNReal.ofReal (‖X z‖ ^ 2))) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ (vectorDensity_meas X)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [packetMultiplier_apply (energy hσ.cone) ht y X] with z hz
  rw [ENNReal.toReal_ofReal (sq_nonneg _), hz, RCLike.inner_apply, mul_assoc, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.real_smul, mul_comm]

theorem vectorSpectrum_unique {X : Lp ℂ 2 σ} {ρ : FiniteMeasure EnergyPoint}
    (hρ : Packet.Represents (hr.axis 0) (J X) ρ) : ρ = vectorSpectrum X := by
  have hX := vectorSpectrum_represents hσ hd J hJ (hr := hr) X
  exact packetEnergyFourier_injective _ _ hρ.positive hX.positive
    (fun t ht y => (hρ.coeff t ht y).trans (hX.coeff t ht y).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
