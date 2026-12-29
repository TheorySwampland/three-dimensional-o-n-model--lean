module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Certificate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Integrable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost.Amplitude
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! The spacetime phase reads the same Fourier window in the boost
calculation. The coefficient of time translation is the positive
energy moment. The factor `Complex.I` belongs to the derivative of
`Boost.wave`. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Filter MeasureTheory Set
open Critical.Rotation (EnergyPoint Plane)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (packetEnergyFourierKernel)
open scoped ComplexConjugate ContDiff

variable {σ : Measure EnergyPoint} {τ : Measure ℝ} {q C : ℝ} {f : ℝ → ℝ}

private theorem origin_wave (p : Boost.Event) (z : EnergyPoint) :
    Boost.wave (Turn.origin p z) = timePhaseSymbol p.1 z * packetEnergyFourierKernel 0 p.2 z := by
  rw [Turn.origin, add_assoc, Boost.wave_add]
  congr 1
  · simp only [Boost.wave, timePhaseSymbol, Complex.ofReal_mul, mul_assoc]
  · unfold Boost.wave packetEnergyFourierKernel
    simp only [zero_mul, neg_zero, Complex.ofReal_zero, zero_add, PiLp.inner_apply,
      Fin.sum_univ_two, Real.inner_apply]
    apply congrArg Complex.exp
    push_cast
    ring

theorem spacetimeWindow_transform (f : ℝ → ℝ) (n : ℕ) (z : EnergyPoint) :
    (∫ p : Boost.Event, (spacetimeWindow f n p : ℂ) * Boost.wave (Turn.origin p z)) =
      smearedTransform f n z := by
  rw [← spacetimeTransform_window, spacetimeTransform, Measure.volume_eq_prod]
  exact integral_congr_ae (.of_forall fun p => congrArg ((spacetimeWindow f n p : ℂ) * ·)
    (origin_wave p z))

theorem transform_timeMoment (hm : σ.map Prod.fst = τ) (hq : 0 < q)
    (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (n : ℕ) :
    let A := Boost.amplitude (smearedTransform f n) (spacetimeWindow f n)
    Integrable (Boost.tangent A Boost.initial Boost.frequency) (σ.prod volume) ∧
      (∫ p, Boost.tangent A Boost.initial Boost.frequency p ∂σ.prod volume) =
        ((∫ z, z.1 * ‖smearedTransform f n z‖ ^ 2 ∂σ) : ℂ) := by
  let X := smearedTransform f n
  let w := spacetimeWindow f n
  let A := Boost.amplitude X w
  let _ : SigmaFinite (Spectral.weight q) := by
    rw [Spectral.weight]
    exact SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top
  have hτ : SigmaFinite τ := Measure.sigmaFinite_of_le (C.toNNReal • Spectral.weight q) hcap
  let _ : SigmaFinite σ := SigmaFinite.of_map σ measurable_fst.aemeasurable (hm.symm ▸ hτ)
  have hX : Integrable X σ := by
    apply (integrable_norm_iff (smearedTransform_memLp
      (joint_transform_memLp hm hq hcap hf hfc) n).aestronglyMeasurable).mp
    simpa only [pow_zero, one_mul] using smeared_integrable hm hq hcap hf hfc n 0
  have hw : Integrable w :=
    (spacetimeWindow_smooth hf n).continuous.integrable_of_hasCompactSupport (spacetimeWindow_compact hfc n)
  have hpos : ∀ᵐ z ∂σ, 0 < z.1 := by
    have hτpos := (Measure.absolutelyContinuous_of_le_smul hcap).ae_le (Spectral.positive q)
    rw [← hm] at hτpos
    exact (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioi).mp hτpos
  have hi : Integrable (fun p => ‖A p‖ * |Boost.frequency p|) (σ.prod volume) := by
    refine (Boost.amplitude_moment 1 (smeared_integrable hm hq hcap hf hfc n 1) hw).congr ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := σ)
      (ν := (volume : Measure Boost.Event))).ae hpos] with p hp
    exact congrArg (‖A p‖ * ·) ((pow_one _).trans (abs_of_nonneg hp.le).symm)
  have hT := Boost.tangent_integrable (Boost.amplitude_integrable hX hw) Boost.measurable_initial
    (show Measurable Boost.frequency by unfold Boost.frequency; fun_prop) hi
  refine ⟨hT, ?_⟩
  rw [integral_prod _ hT]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  have he (p : Boost.Event) : Boost.tangent A Boost.initial Boost.frequency (z, p) =
      ((z.1 : ℂ) * conj (X z)) * ((w p : ℂ) * Boost.wave (Turn.origin p z)) := by
    unfold A Boost.tangent Boost.amplitude Boost.initial Boost.frequency
    dsimp only
    ring
  change (∫ p : Boost.Event, Boost.tangent A Boost.initial Boost.frequency (z, p)) = _
  rw [integral_congr_ae (.of_forall he), integral_const_mul]
  change (z.1 : ℂ) * conj (X z) *
    (∫ p : Boost.Event, (spacetimeWindow f n p : ℂ) * Boost.wave (Turn.origin p z)) =
    (z.1 : ℂ) * (‖X z‖ : ℂ) ^ 2
  rw [spacetimeWindow_transform, mul_assoc, mul_comm (conj (X z)), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
