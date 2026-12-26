module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Budget
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Marginal
import Mathlib.Tactic

/-! Integrability and marginal identities for the two quadratic charges
in the actual replica experiment. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent

open MeasureTheory Set Linear Coordinate Real
open Replica (Sample Stack law)

variable {V κ : Type} [Fintype V] [Fintype κ] [DecidableEq V]
  {g : (V → ℝ) → V → ℝ} {L : Matrix (Option κ) (Option κ) ℝ} {q σ M : ℝ}
  {μ : Measure (V → ℝ)} [IsProbabilityMeasure μ]

theorem continuous_displacement (L : Matrix (Option κ) (Option κ) ℝ) (s : ℝ)
    (hg : ∃ K, LipschitzWith K g) : Continuous (displacement L s g) := by
  obtain ⟨_, h⟩ := hg
  exact continuous_const.matrix_mulVec
    (lipschitzWith_oriented s (lipschitzWith_stack h)).continuous

theorem measurable_displacement (L : Matrix (Option κ) (Option κ) ℝ) (b s : ℝ) (d : V → ℝ)
    (hg : ∃ K, LipschitzWith K g) :
    Measurable (fun ω : Sample κ V =>
      displacement L s g (encode b (fun p => d p.2) ω.1)) :=
  (continuous_displacement L s hg).measurable.comp
    ((measurable_encode b _).comp measurable_fst)

theorem integrable_square (γ : κ → Bool) (hσ : 0 < σ) (b s : ℝ) (d : V → ℝ)
    (hL : Dissipative L q) (hq : 1 ≤ q) (hg : ∃ K, LipschitzWith K g)
    (hM : ∀ x i, |g x i| ≤ M) :
    Integrable (fun ω => square (displacement L s g (encode b (fun p => d p.2) ω.1)))
      (law μ γ σ) := by
  have := Replica.probability_law μ γ hσ
  have hm := measurable_displacement L b s d hg
  unfold square
  refine integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun i _ => ?_
  have hi := ((measurable_pi_apply (c, i)).comp hm).pow_const (2 : ℕ)
  refine Integrable.of_bound hi.aestronglyMeasurable ((√(Fintype.card (Option κ) : ℝ) * M) ^ 2)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_sq]
  exact sq_le_sq.mpr ((hL.abs_displacement_le hq hM s _ c i).trans (le_abs_self _))

theorem integrable_jacobianError (γ : κ → Bool) (hσ : 0 < σ) (b : ℝ) (d : V → ℝ)
    (hg : ∃ K, LipschitzWith K g) :
    Integrable (fun ω => jacobianError g (encode b (fun p => d p.2) ω.1)) (law μ γ σ) := by
  have hi := Transport.integrable_hsSq_jac (μ := μ.map (encode b d)) hg
  have hv := hi.comp_measurable (measurable_encode b d)
  simp only [jacobianError, jacobian_eq_jac]
  exact integrable_finsetSum _ fun c _ => Replica.integrable_replica γ hσ c hv

theorem integral_jacobianError_eq (γ : κ → Bool) (hσ : 0 < σ) (b : ℝ) (d : V → ℝ)
    (hg : ∃ K, LipschitzWith K g) :
    (∫ ω, jacobianError g (encode b (fun p => d p.2) ω.1) ∂law μ γ σ) =
      Fintype.card (Option κ) * ∫ w, hsSq (jacobian g (encode b d w)) ∂μ := by
  have hi := Transport.integrable_hsSq_jac (μ := μ.map (encode b d)) hg
  have hv := hi.comp_measurable (measurable_encode b d)
  simp only [jacobianError, jacobian_eq_jac]
  erw [integral_finsetSum _ (fun c _ => Replica.integrable_replica γ hσ c hv)]
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun c _ => Replica.integral_replica γ hσ c hv.aestronglyMeasurable

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent
