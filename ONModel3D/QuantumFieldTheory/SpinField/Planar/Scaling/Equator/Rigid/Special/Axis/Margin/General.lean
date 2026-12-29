module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Event
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! An arbitrary localized real window has the same boost certificate as the special slab windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open MeasureTheory NonzeroQFT Vacuum
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (energy)
open UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Sector
open UniqueCFT.Geometry.Cone (vertical)
open scoped ComplexConjugate

variable {σ : Measure EnergyPoint} [SigmaFinite σ] {w : Turn.Event → ℝ}

private theorem read_timeMoment (hσ : ∀ᵐ z ∂σ, z ∈ coordinateSpectralCone)
    (hw : Integrable w) (hx : Integrable (Reading.read w) σ)
    (hx' : Integrable (fun z => z.1 * ‖Reading.read w z‖) σ) :
    let A := Boost.amplitude (Reading.read w) w
    Integrable (Boost.tangent A Boost.initial Boost.frequency) (σ.prod volume) ∧
      (∫ p, Boost.tangent A Boost.initial Boost.frequency p ∂σ.prod volume) =
        Complex.ofReal (∫ z, z.1 * ‖Reading.read w z‖ ^ 2 ∂σ) := by
  let X := Reading.read w
  let A := Boost.amplitude X w
  have hi : Integrable (fun p => ‖A p‖ * |Boost.frequency p|) (σ.prod volume) := by
    have hx₁ : Integrable (fun z => z.1 ^ (1 : ℕ) * ‖X z‖) σ := by
      simpa only [pow_one] using hx'
    refine (Boost.amplitude_moment 1 hx₁ hw).congr ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := σ)
      (ν := (volume : Measure Boost.Event))).ae (energy hσ)] with p hp
    exact congrArg (‖A p‖ * ·) ((pow_one _).trans (abs_of_nonneg hp).symm)
  have hT := Boost.tangent_integrable (Boost.amplitude_integrable hx hw) Boost.measurable_initial
    (show Measurable Boost.frequency by unfold Boost.frequency; fun_prop) hi
  refine ⟨hT, ?_⟩
  rw [integral_prod _ hT, ← integral_complex_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have he (p : Boost.Event) : Boost.tangent A Boost.initial Boost.frequency (z,p) =
      ((z.1 : ℂ) * conj (X z)) * Reading.source w z p := by
    unfold A Boost.tangent Boost.amplitude Boost.initial Boost.frequency Reading.source
    dsimp only
    ring
  change (∫ p : Boost.Event, Boost.tangent A Boost.initial Boost.frequency (z,p)) =
    (z.1 : ℂ) * (‖X z‖ : ℂ) ^ 2
  rw [integral_congr_ae (.of_forall he), integral_const_mul]
  change (z.1 : ℂ) * conj (X z) * X z = _
  rw [mul_assoc, mul_comm (conj (X z)), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E} {u : Lp ℂ 2 σ} {T : ℝ}

theorem general_window (K : Kinematics G) (H : Shift G) (hB : Boost.Transports G J)
    (hs : ∀ t > (0 : ℝ), ∀ θ, StandardAt (G.net.alg (wedge t 0 θ)) G.vacuum)
    (hσ : ∀ᵐ z ∂σ, z ∈ coordinateSpectralCone)
    (hT : 0 < T) (hl : J u ∈ network G (cone (vertical T)))
    (hw : Integrable w) (hc : HasCompactSupport w) (hu : ⇑u =ᵐ[σ] Reading.read w)
    (hx : Integrable (Reading.read w) σ)
    (hx' : ∀ k : ℕ, Integrable (fun z => z.1 ^ k * ‖Reading.read w z‖) σ) :
    Constants (network G) (J u) ∧
      Supports (network G) (J u) T (∫ z, z.1 * ‖Reading.read w z‖ ^ 2 ∂σ) := by
  obtain ⟨hA,he⟩ := read_timeMoment hσ hw hx (by simpa only [pow_one] using hx' 1)
  refine Boost.physical K H hT hl hs hσ hx hx' hw hc hA he ?_
  intro t _ θ s
  obtain ⟨v,hv,hv'⟩ := hB w u hu t θ s
  exact Boost.diagonal_eq J hx hw hu hv hv'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
