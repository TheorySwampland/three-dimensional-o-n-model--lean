module

public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Approximation
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! A weak variational criterion. The observable need only be continuous
and invariant under the local changes of sign of its first component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost

open FixedCenter.Large
open MeasureTheory
open FixedCenter.Large.Projection (Poly visible outside mem_outside)
open FixedCenter.Large.Sign (Blind)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {β h D : ℝ} {p : Site →+ T}

omit [AddCommGroup T] [DecidableEq T] in
theorem residual (μ : Measure (T → Spin N)) [IsProbabilityMeasure μ] {F : (T → Spin N) → ℝ}
    (hF : Continuous F) (R : C(T → Spin N, ℝ)) (hR : (∫ σ, R σ ∂μ) = 0) :
    ProbabilityTheory.variance F μ =
      (∫ σ, (F σ - (∫ τ, F τ ∂μ) - R σ) ^ 2 ∂μ) +
        2 * (∫ σ, F σ * R σ ∂μ) - (∫ σ, R σ ^ 2 ∂μ) := by
  let c := ∫ τ, F τ ∂μ
  have hi {f : (T → Spin N) → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₁ := hi (((hF.sub (continuous_const (y := c))).sub R.continuous).pow 2)
  have h₂ := (hi (hF.mul R.continuous)).const_mul 2
  have h₃ := hi (R.continuous.pow 2)
  have h₄ := (hi R.continuous).const_mul (2 * c)
  rw [ProbabilityTheory.variance_eq_integral hF.aemeasurable]
  refine Eq.trans (b := ∫ σ, ((F σ - c - R σ)^2 + 2 * (F σ * R σ) - R σ ^ 2) -
      (2 * c) * R σ ∂μ) ?_ ?_
  · refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    change (F σ - c)^2 = _
    ring
  · erw [integral_sub ((h₁.add h₂).sub h₃) h₄, integral_sub (h₁.add h₂) h₃,
      integral_add h₁ h₂, integral_const_mul, integral_const_mul, hR, mul_zero, sub_zero]
    rfl

theorem variance_of_test (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hh : 0 < h)
    {F : (T → Spin N) → ℝ} (hF : Continuous F) (hb : Blind 0 F)
    (ht : ∀ ψ ∈ visible T (0 : Fin N) 0,
      2 * (∫ σ, F σ * flux β p h ψ σ ∂law N β p h) ≤
        D + ∫ σ, fluxC 0 (full N β p h) ψ σ ^ 2 ∂law N β p h) :
    ProbabilityTheory.variance F (law N β p h) ≤ D := by
  let μ := law N β p h
  let G : C(T → Spin N, ℝ) :=
    ⟨fun σ => F σ - (∫ τ, F τ ∂μ), hF.sub continuous_const⟩
  have hG : Blind 0 G := fun ε σ => congrArg (· - ∫ τ, F τ ∂μ) (hb ε σ)
  have h0 : (∫ σ, G σ ∂μ) = 0 := by
    change (∫ σ, F σ - (∫ τ, F τ ∂μ) ∂μ) = 0
    rw [integral_sub (hF.integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨ψ, hψ, he⟩ := exists_flux_law hN hβ hh hG h0 hε
  let R := fluxC 0 (full N β p h) ψ
  have he' : (∫ σ, (F σ - (∫ τ, F τ ∂μ) - R σ) ^ 2 ∂μ) ≤ ε := he
  have ht' : 2 * (∫ σ, F σ * R σ ∂μ) ≤ D + (∫ σ, R σ ^ 2 ∂μ) := by
    simpa only [R, μ, fluxC_full β p h hψ] using ht ψ hψ
  rw [residual μ hF R (law_centered β p h ψ)]
  linarith only [he', ht']

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost
end
