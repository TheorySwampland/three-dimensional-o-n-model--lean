module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Transform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost.Window
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! The cut properties of an arbitrary compact real window of the scalar
spectrum. Its first energy moment is the coefficient of the time shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence

open MeasureTheory NonzeroQFT Vacuum Margin
open Turn (Event origin)
open Critical.Rotation (EnergyPoint)
open UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Sector
open UniqueCFT.Geometry.Cone (vertical)
open scoped ContDiff ComplexConjugate

variable {σ : Measure EnergyPoint} [SigmaFinite σ] {q C T : ℝ} {w : Event → ℝ}

theorem time_moment (hq : 0 < q) (hcap : σ.map Prod.fst ≤ ENNReal.ofReal C • Spectral.weight q)
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    Integrable (Boost.tangent (Boost.amplitude (transform w) w) Boost.initial Boost.frequency)
      (σ.prod volume) ∧
    (∫ p, Boost.tangent (Boost.amplitude (transform w) w) Boost.initial Boost.frequency p
      ∂σ.prod volume) = ((∫ z, z.1 * ‖transform w z‖^2 ∂σ : ℝ) : ℂ) := by
  let X := transform w
  let A := Boost.amplitude X w
  have hX : Integrable X σ := by
    apply (integrable_norm_iff (transform_measurable hw.continuous).aestronglyMeasurable).mp
    simpa only [pow_zero,one_mul] using transform_moment hq hcap hw hc 0
  have hi : Integrable w := hw.continuous.integrable_of_hasCompactSupport hc
  have ha : Integrable (fun p => ‖A p‖ * |Boost.frequency p|) (σ.prod volume) := by
    refine (Boost.amplitude_moment 1 (transform_moment hq hcap hw hc 1) hi).congr ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := σ)
      (ν := (volume : Measure Event))).ae (energy_pos hcap)] with p hp
    exact congrArg (‖A p‖ * ·) ((pow_one _).trans (abs_of_nonneg hp.le).symm)
  have hT := Boost.tangent_integrable (Boost.amplitude_integrable hX hi) Boost.measurable_initial
    (show Measurable Boost.frequency by unfold Boost.frequency; fun_prop) ha
  refine ⟨hT,?_⟩
  rw [integral_prod _ hT,← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have he (p : Event) : Boost.tangent A Boost.initial Boost.frequency (z,p) =
      ((z.1 : ℂ) * conj (X z)) * ((w p : ℂ) * Boost.wave (origin p z)) := by
    unfold A Boost.tangent Boost.amplitude Boost.initial Boost.frequency
    dsimp only
    ring
  change (∫ p : Event, Boost.tangent A Boost.initial Boost.frequency (z,p)) = _
  rw [integral_congr_ae (.of_forall he),integral_const_mul]
  change (z.1 : ℂ) * conj (X z) * X z = ((z.1 * ‖X z‖^2 : ℝ) : ℂ)
  rw [mul_assoc,mul_comm (conj (X z)),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E}

theorem window (K : Kinematics G) (H : Shift G) (hB : Boost.Transports G J)
    (hs : ∀ t > (0:ℝ), ∀ θ, StandardAt (G.net.alg (wedge t 0 θ)) G.vacuum)
    (hσ : ∀ᵐ z ∂σ, z ∈ coordinateSpectralCone) (hq : 0 < q)
    (hcap : σ.map Prod.fst ≤ ENNReal.ofReal C • Spectral.weight q)
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) {u : Lp ℂ 2 σ}
    (hu : ⇑u =ᵐ[σ] transform w) (hT : 0 < T) (hl : J u ∈ network G (cone (vertical T))) :
    Constants (network G) (J u) ∧
      Supports (network G) (J u) T (∫ z, z.1 * ‖transform w z‖^2 ∂σ) := by
  have hx' := transform_moment hq hcap hw hc
  have hx : Integrable (transform w) σ := by
    apply (integrable_norm_iff (transform_measurable hw.continuous).aestronglyMeasurable).mp
    simpa only [pow_zero,one_mul] using hx' 0
  have hi : Integrable w := hw.continuous.integrable_of_hasCompactSupport hc
  obtain ⟨hA,he⟩ := time_moment hq hcap hw hc
  refine Boost.physical K H hT hl hs hσ hx hx' hi hc hA he fun t _ θ s => ?_
  obtain ⟨v,hv,hv'⟩ := hB w u hu t θ s
  exact Boost.diagonal_eq J hx hi hu hv hv'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence
end
