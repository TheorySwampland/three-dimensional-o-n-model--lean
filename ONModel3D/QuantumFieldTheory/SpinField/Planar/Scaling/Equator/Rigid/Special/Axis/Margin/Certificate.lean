module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.TimeShift
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! The translated compact test, its positive-frequency transform and its physical vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical MeasureTheory Filter Set QFTInfra.Foundation
open Critical.Rotation (EnergyPoint Plane)
open NonGaussian.Harmonic.Spectrum (Law)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (packetEnergyFourierKernel)
open Poisson (transform)
open scoped ContDiff InnerProductSpace ComplexConjugate

variable {σ : Measure EnergyPoint} {τ : Measure ℝ} {q C : ℝ} {f : ℝ → ℝ}

def spacetimeTransform (F : ℝ × Plane → ℝ) (z : EnergyPoint) : ℂ :=
  ∫ p, (F p : ℂ) * (timePhaseSymbol p.1 z * packetEnergyFourierKernel 0 p.2 z)
    ∂((volume : Measure ℝ).prod (volume : Measure Plane))

theorem spacetimeTransform_window (f : ℝ → ℝ) (n : ℕ) (z : EnergyPoint) :
    spacetimeTransform (spacetimeWindow f n) z = smearedTransform f n z := by
  rw [spacetimeTransform, smearedTransform, spatialFactor]
  calc
    _ = (∫ s, (f s : ℂ) * timePhaseSymbol s z) *
        (∫ y, (spatialWindow n y : ℂ) * packetEnergyFourierKernel 0 y z) := by
      rw [← integral_prod_mul]
      refine integral_congr_ae (.of_forall fun p => ?_)
      change ((f p.1 * spatialWindow n p.2 : ℝ) : ℂ) * _ = _
      rw [Complex.ofReal_mul]
      ring
    _ = _ := by
      simp only [transform, Complex.real_smul]
      congr 1
      refine integral_congr_ae (.of_forall fun s => ?_)
      exact congrArg (fun u : ℂ => (f s : ℂ) * Complex.exp u) (by ring)

theorem spacetimeTransform_shift (a : ℝ) (f : ℝ → ℝ) (n : ℕ) (z : EnergyPoint) :
    spacetimeTransform (spacetimeWindow (fun s => f (s - a)) n) z =
      timePhaseSymbol a z * smearedTransform f n z := by
  rw [spacetimeTransform_window, smearedTransform, smearedTransform, transform_translate, mul_assoc]

theorem smearedVector_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E) {g : ℝ → ℝ} {n m : ℕ}
    (hf : MemLp (smearedTransform f n) 2 σ) (hg : MemLp (smearedTransform g m) 2 σ) (a b : ℝ) :
    ⟪smearedVector (shiftedEmbedding J a) f n, smearedVector (shiftedEmbedding J b) g m⟫_ℂ =
      ∫ z, conj (spacetimeTransform (spacetimeWindow (fun s => f (s - a)) n) z) *
        spacetimeTransform (spacetimeWindow (fun s => g (s - b)) m) z ∂σ := by
  rw [smearedVector, dite_eq_left hf, smearedVector, dite_eq_left hg]
  change ⟪J (timePhase a (hf.toLp _)), J (timePhase b (hg.toLp _))⟫_ℂ = _
  rw [LinearIsometry.inner_map_map, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [timePhase_apply a (hf.toLp _), timePhase_apply b (hg.toLp _),
    hf.coeFn_toLp, hg.coeFn_toLp] with z hfa hgb hfv hgv
  rw [hfa, hgb, hfv, hgv, RCLike.inner_apply, spacetimeTransform_shift, spacetimeTransform_shift, mul_comm]

theorem smeared_certificate {G : Point 2 → ℝ} {M : MomentFamily 2} {K : Rotation.Kernel 2}
    {c : ℝ} {hr : Rotation.JointMirrors M} (hσ : Law G σ) (hd : Rotation.ChartDensity M K)
    (J : Lp ℂ 2 σ →ₗᵢ[ℂ] (hr.axis 0).gram.Space)
    (hJ : ∀ z, J (Embedding.packet hσ z) = Embedding.spin (hr.axis 0) c z)
    (hm : σ.map Prod.fst = τ) (hq : 0 < q) (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (a : ℝ) (n : ℕ) :
    let F := spacetimeWindow (fun s => f (s - a)) n
    let x := smearedVector (shiftedEmbedding J a) f n
    location 0 '' tsupport F = location a '' tsupport (spacetimeWindow f n) ∧
      (∀ v : Embedding.Site, ⟪Embedding.spin (hr.axis 0) c v, x⟫_ℂ =
        ∫ z, conj (packetEnergyFourierKernel v.1 v.2 z) * spacetimeTransform F z ∂σ) ∧
      ∃ ρ : FiniteMeasure EnergyPoint, Packet.Represents (hr.axis 0) x ρ ∧
        Integrable Prod.fst ρ.toMeasure ∧
        (∫ z, z.1 ∂ρ.toMeasure) = ∫ z, z.1 * ‖smearedTransform f n z‖ ^ 2 ∂σ := by
  let F := spacetimeWindow (fun s => f (s - a)) n
  have hs := smearedTransform_memLp (joint_transform_memLp hm hq hcap hf hfc) n
  let X := hs.toLp (smearedTransform f n)
  have hx : smearedVector (shiftedEmbedding J a) f n = shiftedEmbedding J a X := by
    rw [smearedVector, dite_eq_left hs]
  refine ⟨location_shift a f n, ?_, vectorSpectrum X, ?_, ?_, ?_⟩
  · intro v
    rw [hx, ← hJ v]
    change ⟪J (Embedding.packet hσ v), J (timePhase a X)⟫_ℂ = _
    rw [LinearIsometry.inner_map_map, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Embedding.packet_apply hσ v, timePhase_apply a X, hs.coeFn_toLp] with z hv ht hu
    change X z = smearedTransform f n z at hu
    rw [hv, ht, hu, RCLike.inner_apply, spacetimeTransform_shift, mul_comm]
  · rw [hx]
    exact shiftedEmbedding_represents hσ hd J hJ (hr := hr) a
      (vectorSpectrum_represents hσ hd J hJ (hr := hr) X)
  · apply (vectorSpectrum_integrable X).mpr
    refine (((smearedEnergy_tendsto hm hq hcap hf hfc).1 n).congr ?_)
    filter_upwards [hs.coeFn_toLp.symm] with z hz
    exact congrArg (fun w : ℂ => z.1 * ‖w‖ ^ 2) hz
  · refine (vectorSpectrum_energy X).trans (integral_congr_ae ?_)
    filter_upwards [hs.coeFn_toLp] with z hz
    exact congrArg (fun w : ℂ => z.1 * ‖w‖ ^ 2) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
