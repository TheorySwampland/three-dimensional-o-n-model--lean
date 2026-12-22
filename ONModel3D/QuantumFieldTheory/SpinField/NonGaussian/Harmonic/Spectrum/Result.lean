module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Polar

/-! The two harmonic profiles have positive Yukawa mixtures and a common mass shell convention, with no further extraction. -/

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

def mixing (σ : Measure EnergyPoint) := ENNReal.ofReal (2 * Real.pi) • base σ
def shellWeight (x : ℝ × Plane) := ENNReal.ofReal (2 * Real.pi * yukawaEnergy x.1 x.2)⁻¹
def oneParticle (μ : Measure ℝ) := (μ.prod (volume : Measure Plane)).withDensity shellWeight

theorem oneParticle_mixing (σ : Measure EnergyPoint) :
    oneParticle (mixing σ) = lifted (base σ) := by
  let c := ENNReal.ofReal (2 * Real.pi)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2*Real.pi)).ne'
  have hf : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hw : shellWeight = c⁻¹ • inverseEnergy := by
    funext x
    rw [Pi.smul_apply,smul_eq_mul,shellWeight,inverseEnergy,shell,mul_inv,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2*Real.pi)]
  rw [oneParticle,mixing,Measure.prod_smul_left,withDensity_smul_measure,hw,
    withDensity_smul _ measurable_inverseEnergy,smul_smul,ENNReal.mul_inv_cancel hc hf,one_smul]
  rfl

structure Yukawa (G : Point 2 → ℝ) (μ : Measure ℝ) : Prop where
  locallyFinite : IsLocallyFiniteMeasure μ
  nonneg : ∀ᵐ m ∂μ, 0 ≤ m
  integrable : ∀ t : ℝ, 0 < t → Integrable (fun m => Real.exp (-(t*m))) μ
  radial : Radial G
  axis : ∀ t : ℝ, 0 < t → G (axisPoint t) = (∫ m, Real.exp (-(t*m)) ∂μ) / t

theorem Law.mixture (h : Law G σ) (hr : Radial G)
    (hd : Tendsto (fun t => G (axisPoint t)) atTop (𝓝 0)) : Yukawa G (mixing σ) := by
  have hl := h.base_local hr
  refine ⟨Measure.isLocallyFiniteMeasure_smul _ ENNReal.ofReal_ne_top,
    ?_,fun t ht => ?_,hr,fun t ht => ?_⟩
  · rw [ae_iff,mixing,smul_apply,ae_iff.mp (base_nonneg σ),smul_zero]
  · apply (Integrable.smul_measure _ ENNReal.ofReal_ne_top)
    have hi := (h.density_integrable hr hd ht).integral_prod_left
    refine (hi.const_mul (t/(2*Real.pi))).congr ?_
    filter_upwards [base_nonneg σ] with m hm
    change t/(2*Real.pi) * (∫ y, (yukawaEnergy m y)⁻¹ *
      Real.exp (-(t*yukawaEnergy m y))) = _
    rw [polar ht,abs_of_nonneg hm]
    field_simp
  rw [h.depth hr hd ht,mixing,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,integral_const_mul,integral_div,mul_div_assoc]

theorem Yukawa.value {μ : Measure ℝ} (h : Yukawa G μ) {X : Point 2} (hx : X ≠ 0) :
    G X = ∫ m, Real.exp (-(Magnetic.length X*m))/Magnetic.length X ∂μ := by
  rw [h.radial X,h.axis _ (Magnetic.length_pos hx),integral_div]

theorem representation [f.NeBot] (h : Limit.Joint ν η f v) (hη : 0 < η)
    (hη' : η < 1/8) (b : Mode) :
    ∃ μ, Yukawa (profile ν f v b) μ ∧
      Law (profile ν f v b) ((oneParticle μ).map shell) := by
  obtain ⟨σ,hs⟩ := exists_law h hη hη' b
  have hr : Radial (profile ν f v b) := Cluster.radial h hη hη' b
  have hd := axis_decay h b
  exact ⟨mixing σ,hs.mixture hr hd,by rwa [oneParticle_mixing,hs.on_shell hr hd]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum
end
