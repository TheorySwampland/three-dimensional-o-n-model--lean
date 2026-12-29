module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost.Amplitude
import Mathlib.Tactic.Ring

/-! The cone and the first two absolute moments dominate the
integrated boost slope and its quadratic error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost

open MeasureTheory
open Critical.Rotation (EnergyPoint)
open NonzeroQFT (coordinateSpectralCone)

variable {σ : Measure EnergyPoint} {X : EnergyPoint → ℂ} {w : Event → ℝ}
    {A : Sample → ℂ} {μ : Measure Sample} {u : Sample → ℝ} {C : ℝ}

private theorem control (hA : Integrable A μ)
    (h₁ : Integrable (fun p => ‖A p‖ * frequency p) μ)
    (hu : Measurable u)
    (hb : ∀ᵐ p ∂μ, A p = 0 ∨ |u p| ≤ C * frequency p) :
    Integrable (fun p => ‖A p‖ * |u p|) μ := by
  refine (h₁.const_mul C).mono' (hA.1.norm.mul hu.abs.aestronglyMeasurable) ?_
  filter_upwards [hb] with p hp
  rcases hp with h | h
  · simp [h]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖A p‖ * |u p|),mul_left_comm C]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

private theorem second (hA : Integrable A μ)
    (h₂ : Integrable (fun p => ‖A p‖ * frequency p ^ 2) μ)
    (hu : Measurable u)
    (hb : ∀ᵐ p ∂μ, A p = 0 ∨ |u p| ≤ C * frequency p) :
    Integrable (fun p => ‖A p‖ * (2 * u p ^ 2)) μ := by
  refine (h₂.const_mul (2*C^2)).mono' (hA.1.norm.mul
    (measurable_const.mul (hu.pow_const 2)).aestronglyMeasurable) ?_
  filter_upwards [hb] with p hp
  rcases hp with h | h
  · simp [h]
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow] at hh
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖A p‖ * (2 * u p ^ 2))]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh zero_le_two)
    (norm_nonneg _)).trans_eq (by ring)

theorem integrable_phase (hσ : ∀ᵐ z ∂σ, z ∈ coordinateSpectralCone)
    (hx : Integrable X σ) (hx' : ∀ k : ℕ, Integrable (fun z => z.1^k * ‖X z‖) σ)
    (hw : Integrable w) (hc : HasCompactSupport w) (θ t : ℝ) :
    Integrable (fun p => ‖amplitude X w p‖ * |odd θ t p|) (σ.prod volume) ∧
    Integrable (fun p => ‖amplitude X w p‖ *
      (2 * odd θ t p^2 + |odd θ t p| + |even θ t p|)) (σ.prod volume) := by
  have hA := amplitude_integrable hx hw
  have h₁ := amplitude_moment 1 (hx' 1) hw
  simp only [pow_one] at h₁
  have h₂ := amplitude_moment 2 (hx' 2) hw
  obtain ⟨C,hC⟩ := amplitude_control (X := X) hσ hc θ t
  have ho := hC.mono fun _ h => h.imp_right And.left
  have he := hC.mono fun _ h => h.imp_right And.right
  have ha := control hA h₁ (measurable_odd θ t) ho
  have hb := control hA h₁ (measurable_even θ t) he
  have hs := second hA h₂ (measurable_odd θ t) ho
  refine ⟨ha,?_⟩
  simp only [mul_add]
  exact (hs.add ha).add hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost
