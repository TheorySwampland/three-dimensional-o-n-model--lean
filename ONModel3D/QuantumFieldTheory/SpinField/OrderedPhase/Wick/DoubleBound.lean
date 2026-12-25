module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-! Two ordinary slots paired against separate square-integrable
factors. Combining their two square roots retains all five powers of
the common cell radius for every positive radius. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R : ℕ → Scale} {μ : FieldLaw N}

theorem local_double_bound_of_moment (hi : ∀ (n : ℕ) (f : Fin n → SpinTest N),
      Integrable (fun ω : Field N => ∏ i, ω (f i)) μ.toMeasure) (hm : HasLocalMoment μ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (H₁ H₂ : Field N → ℝ),
      Integrable (fun ω => (H₁ ω)^2) μ.toMeasure → Integrable (fun ω => (H₂ ω)^2) μ.toMeasure →
      ∀ (x : Point 2) (r M L : ℝ), 0 < r → 0 ≤ M → 0 ≤ L → ∀ f g : SpinTest N,
      (∀ y, ‖f y‖ ≤ M) → (∀ y, ‖g y‖ ≤ L) → (∀ y, r < ‖y-x‖ → f y = 0) →
      (∀ y, r < ‖y-x‖ → g y = 0) →
      |(∫ ω, ω f * H₁ ω ∂μ.toMeasure) * (∫ ω, ω g * H₂ ω ∂μ.toMeasure)| ≤
        D * r^5 * M * L * Real.sqrt (∫ ω, (H₁ ω)^2 ∂μ.toMeasure) *
          Real.sqrt (∫ ω, (H₂ ω)^2 ∂μ.toMeasure) := by
  obtain ⟨D,hD,H⟩ := hm 1
  refine ⟨D,hD,?_⟩
  intro H₁ H₂ h₁ h₂ x r M L hr hM hL f g hf hg hsf hsg
  have hs (u : SpinTest N) {A : ℝ} (hA : 0 ≤ A) (hu : ∀ y, ‖u y‖ ≤ A)
      (hsu : ∀ y, r < ‖y-x‖ → u y = 0)
      (K : Field N → ℝ) (hK : Integrable (fun ω => (K ω)^2) μ.toMeasure) :
      |∫ ω, ω u * K ω ∂μ.toMeasure| ≤
        Real.sqrt (D * r^5) * A * Real.sqrt (∫ ω, (K ω)^2 ∂μ.toMeasure) := by
    have hs₂ : Integrable (fun ω : Field N => (ω u)^2) μ.toMeasure := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        hi 2 (fun _ => u)
    have hb := H x r A hr hA u hu hsu
    rw [Nat.mul_one, pow_one, ← mul_assoc] at hb
    refine (abs_integral_mul_le_sqrt hs₂ hK).trans
      (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hb).trans_eq ?_) (Real.sqrt_nonneg _))
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hA]
  rw [abs_mul]
  refine (mul_le_mul (hs f hM hf hsf H₁ h₁) (hs g hL hg hsg H₂ h₂)
    (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Real.sqrt (D * r^5)) M, ← sq,
    Real.sq_sqrt (by positivity)]
  ring


theorem exists_local_double_bound (he : InfraredControl β ν) (hβ : 0 < β)
    (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (H₁ H₂ : Field N → ℝ),
      Integrable (fun ω => (H₁ ω)^2) μ.toMeasure → Integrable (fun ω => (H₂ ω)^2) μ.toMeasure →
      ∀ (x : Point 2) (r M L : ℝ), 0 < r → 0 ≤ M → 0 ≤ L → ∀ f g : SpinTest N,
      (∀ y, ‖f y‖ ≤ M) → (∀ y, ‖g y‖ ≤ L) → (∀ y, r < ‖y-x‖ → f y = 0) →
      (∀ y, r < ‖y-x‖ → g y = 0) →
      |(∫ ω, ω f * H₁ ω ∂μ.toMeasure) * (∫ ω, ω g * H₂ ω ∂μ.toMeasure)| ≤
        D * r^5 * M * L * Real.sqrt (∫ ω, (H₁ ω)^2 ∂μ.toMeasure) *
          Real.sqrt (∫ ω, (H₂ ω)^2 ∂μ.toMeasure) :=
  local_double_bound_of_moment (fun n f => (hl.2 n f).1) (exists_local_even_bound he hβ hR hl)
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
