module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Pair
public import NonzeroQFT.SpectralPacketEnergyUnique

/-! Coherent positive time delays of the joint spectrum. A finite measure at one depth determines the measure at each greater depth by the exponential weight. -/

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

open ConstructiveQFT.Model.Ising3D.ScalingLimit (packetEnergyFourier_injective)

def weight (t : ℝ) (q : EnergyPoint) := ENNReal.ofReal (Real.exp (-(t*q.1)))

theorem measurable_weight (t : ℝ) : Measurable (weight t) := by
  unfold weight
  fun_prop

def damp (σ : Measure EnergyPoint) (t : ℝ) := σ.withDensity (weight t)

variable {σ : Measure EnergyPoint}

theorem damp_zero (σ : Measure EnergyPoint) : damp σ 0 = σ := by
  rw [damp,show weight 0 = 1 by funext q; simp [weight],withDensity_one]

theorem damp_add (σ : Measure EnergyPoint) (t s : ℝ) : damp (damp σ t) s = damp σ (t+s) := by
  rw [damp,damp,damp,← withDensity_mul _ (measurable_weight _) (measurable_weight _)]
  congr 1
  funext q
  rw [Pi.mul_apply,weight,weight,weight,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  ring_nf

theorem damp_ac (σ : Measure EnergyPoint) (t : ℝ) : damp σ t ≪ σ :=
  withDensity_absolutelyContinuous ..

theorem damp_finite [IsFiniteMeasure σ] (hσ : ∀ᵐ q ∂σ, 0 ≤ q.1) (ht : 0 ≤ t) :
    IsFiniteMeasure (damp σ t) := by
  apply isFiniteMeasure_of_le σ
  calc
    damp σ t ≤ σ.withDensity 1 := by
      apply withDensity_mono
      filter_upwards [hσ] with q hq
      simpa only [weight,Pi.one_apply,ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hq)))
    _ = σ := withDensity_one

theorem transform_damp (σ : Measure EnergyPoint) (s t : ℝ) (y : Plane) :
    (∫ q, packetEnergyFourierKernel t y q ∂damp σ s) =
      ∫ q, packetEnergyFourierKernel (t+s) y q ∂σ := by
  rw [damp,integral_withDensity_eq_integral_toReal_smul (measurable_weight _)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [weight,ENNReal.toReal_ofReal (Real.exp_nonneg _),
    Complex.real_smul,Complex.ofReal_exp,packetEnergyFourierKernel,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem unique (μ σ : FiniteMeasure EnergyPoint) (hs : 0 ≤ s)
    (hμ : ∀ᵐ q ∂μ.toMeasure, 0 ≤ q.1) (hσ : ∀ᵐ q ∂σ.toMeasure, 0 ≤ q.1)
    (h : ∀ t : ℝ, 0 ≤ t → ∀ y, packetEnergyFourier μ (t+s) y = packetEnergyFourier σ t y) :
    damp μ.toMeasure s = σ.toMeasure := by
  let ρ : FiniteMeasure EnergyPoint := ⟨damp μ.toMeasure s,damp_finite hμ hs⟩
  have he : ρ = σ := by
    apply packetEnergyFourier_injective ρ σ ((damp_ac μ.toMeasure s).ae_le hμ) hσ
    exact fun t ht y => (transform_damp μ.toMeasure s t y).trans (h t ht y)
  exact congrArg FiniteMeasure.toMeasure he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum
end
