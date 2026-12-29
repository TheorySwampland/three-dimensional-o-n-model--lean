module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Vector

/-! First energy moments of time-axis tests and their compact spacetime approximants. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical Filter MeasureTheory QFTInfra.Foundation
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law)
open Poisson (transform)
open scoped ContDiff Topology

variable {σ : Measure EnergyPoint} {τ : Measure ℝ} {q C : ℝ}
    {G : Point 2 → ℝ} {M : MomentFamily 2} {K : Rotation.Kernel 2} {c : ℝ}
    {hr : Rotation.JointMirrors M} (hσ : Law G σ) (hd : Rotation.ChartDensity M K)
    (J : Lp ℂ 2 σ →ₗᵢ[ℂ] (hr.axis 0).gram.Space)
    (hJ : ∀ z, J (Embedding.packet hσ z) = Embedding.spin (hr.axis 0) c z)

include hσ hd hJ

private theorem read_energy {X : Lp ℂ 2 σ} {ρ : FiniteMeasure EnergyPoint} {F : EnergyPoint → ℂ}
    (hρ : Packet.Represents (hr.axis 0) (J X) ρ) (hX : ⇑X =ᵐ[σ] F)
    (hF : Integrable (fun z => z.1 * ‖F z‖ ^ 2) σ) :
    Integrable Prod.fst ρ.toMeasure ∧ (∫ z, z.1 ∂ρ.toMeasure) = ∫ z, z.1 * ‖F z‖ ^ 2 ∂σ := by
  have he : (fun z => z.1 * ‖X z‖ ^ 2) =ᵐ[σ] fun z => z.1 * ‖F z‖ ^ 2 :=
    hX.mono fun z hz => congrArg (fun v : ℂ => z.1 * ‖v‖ ^ 2) hz
  rw [vectorSpectrum_unique hσ hd J hJ (hr := hr) hρ]
  exact ⟨(vectorSpectrum_integrable X).mpr (hF.congr he.symm),
    (vectorSpectrum_energy X).trans (integral_congr_ae he)⟩

theorem vector_energy (hm : σ.map Prod.fst = τ) (hq : 0 < q)
    (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {ρ : FiniteMeasure EnergyPoint} (hρ : Packet.Represents (hr.axis 0) (vector J f) ρ) :
    Integrable Prod.fst ρ.toMeasure ∧ (∫ z, z.1 ∂ρ.toMeasure) = ∫ x, x * ‖transform f x‖ ^ 2 ∂τ := by
  have hfσ := joint_transform_memLp hm hq hcap hf hfc
  rw [vector, dite_eq_left hfσ] at hρ
  obtain ⟨_, hi, he⟩ := window_energy hm hq hcap hf hfc
  obtain ⟨hfi, hfe⟩ := read_energy hσ hd J hJ (hr := hr) hρ hfσ.coeFn_toLp hi
  exact ⟨hfi, hfe.trans he⟩

theorem smearedVector_energy (hm : σ.map Prod.fst = τ) (hq : 0 < q)
    (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {ρ : ℕ → FiniteMeasure EnergyPoint}
    (hρ : ∀ n, Packet.Represents (hr.axis 0) (smearedVector J f n) (ρ n)) :
    (∀ n, Integrable Prod.fst (ρ n).toMeasure) ∧
      Tendsto (fun n => ∫ z, z.1 ∂(ρ n).toMeasure) atTop (𝓝 (∫ x, x * ‖transform f x‖ ^ 2 ∂τ)) := by
  have hfσ := joint_transform_memLp hm hq hcap hf hfc
  obtain ⟨hi, ht⟩ := smearedEnergy_tendsto hm hq hcap hf hfc
  have hread (n : ℕ) : Integrable Prod.fst (ρ n).toMeasure ∧
      (∫ z, z.1 ∂(ρ n).toMeasure) = ∫ z, z.1 * ‖smearedTransform f n z‖ ^ 2 ∂σ := by
    have hs := smearedTransform_memLp hfσ n
    have hn := hρ n
    rw [smearedVector, dite_eq_left hs] at hn
    exact read_energy hσ hd J hJ (hr := hr) hn hs.coeFn_toLp (hi n)
  exact ⟨fun n => (hread n).1, ht.congr fun n => (hread n).2.symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
