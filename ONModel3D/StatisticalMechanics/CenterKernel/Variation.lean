module

public import ONModel3D.StatisticalMechanics.CenterKernel.Event
public import ONModel3D.StatisticalMechanics.CenterKernel.Score
import Mathlib.Tactic.Linarith

/-! The total variation lower bound for the binary posterior,
center-kernel/latent.md, lines 3–27 and rigid.md, lines 39–51. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open MeasureTheory

variable {N : ℕ+} {D : Finset Site} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    {r : SpinConfiguration N → ℝ}

theorem Posterior.lower (h : Posterior D μ ν r) {δ : ℝ} (hd : 0 < δ)
    (ht : δ ≤ windowTV D μ ν) : 2 * δ^2 ≤ score μ ν r := by
  obtain ⟨E, he⟩ := exists_isHahnDecomposition (μ.toMeasure.map (read D))
    (ν.toMeasure.map (read D))
  have hi : Integrable r (mass μ ν) :=
    h.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hl : 2 * δ ≤ ∫ σ, |r σ| ∂mass μ ν := by
    rw [windowTV, he.tvDist_eq, ← neg_sub, h.event E he.measurableSet,
      h.event Eᶜ he.measurableSet.compl, Set.preimage_compl] at ht
    rw [← integral_add_compl ((continuous_read D).measurable he.measurableSet) hi.abs]
    refine le_trans (by linarith : 2 * δ ≤ -(∫ σ in read D ⁻¹' E, r σ ∂mass μ ν) +
      ∫ σ in (read D ⁻¹' E)ᶜ, r σ ∂mass μ ν) ?_
    rw [← integral_neg]
    exact add_le_add (integral_mono hi.neg.integrableOn hi.abs.integrableOn
      (fun _ => neg_le_abs _)) (integral_mono hi.integrableOn hi.abs.integrableOn
      (fun _ => le_abs_self _))
  have hs : Integrable (fun σ => r σ ^ 2) (mass μ ν) :=
    (h.continuous.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb : (∫ σ, 2 * δ * |r σ| ∂mass μ ν) ≤ ∫ σ, r σ ^ 2 + δ^2 ∂mass μ ν := by
    apply integral_mono (hi.abs.const_mul _) (hs.add (integrable_const _))
    intro σ
    change 2 * δ * |r σ| ≤ r σ ^ 2 + δ^2
    linarith only [sq_nonneg (|r σ| - δ), sq_abs (r σ)]
  rw [integral_const_mul, integral_add hs (integrable_const _), integral_const, mass_univ,
    smul_eq_mul] at hb
  unfold score
  linarith [mul_le_mul_of_nonneg_left hl hd.le]

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
