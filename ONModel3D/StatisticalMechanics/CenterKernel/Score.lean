module

public import ONModel3D.StatisticalMechanics.CenterKernel.Test
import Mathlib.Tactic.Ring

/-! Orthogonal increments of the binary posterior under the sum of the
two laws, center-kernel/latent.md, lines 3–27, and rigid.md, lines 39–51. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open MeasureTheory

variable {N : ℕ+} {B D : Finset Site} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    {r s : SpinConfiguration N → ℝ}

theorem Posterior.score_eq (h : Posterior D μ ν r) :
    score μ ν r = (∫ σ, r σ ∂μ.toMeasure) - ∫ σ, r σ ∂ν.toMeasure := by
  simpa only [score, sq] using (h.test r h.continuous h.depends).symm

theorem Posterior.score_le (h : Posterior D μ ν r) : score μ ν r ≤ 2 := by
  refine (integral_mono_of_nonneg (ae_of_all (mass μ ν) fun σ => sq_nonneg (r σ))
    (integrable_const (1 : ℝ)) (ae_of_all _ fun σ =>
      (sq_le_one_iff_abs_le_one _).mpr (h.bound σ))).trans_eq ?_
  rw [integral_const, mass_univ, smul_eq_mul, mul_one]

theorem Posterior.increment (h : Posterior D μ ν r) (h' : Posterior B μ ν s) (hd : D ⊆ B) :
    (∫ σ, (s σ - r σ)^2 ∂mass μ ν) = score μ ν s - score μ ν r := by
  have he : (∫ σ, r σ * s σ ∂mass μ ν) = score μ ν r :=
    (h'.test r h.continuous (h.depends.mono (Finset.coe_subset.mpr hd))).symm.trans h.score_eq.symm
  have hr : Integrable (fun σ => r σ ^ 2) (mass μ ν) :=
    (h.continuous.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs : Integrable (fun σ => s σ ^ 2) (mass μ ν) :=
    (h'.continuous.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hrs : Integrable (fun σ => r σ * s σ) (mass μ ν) :=
    (h.continuous.mul h'.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp (σ) : (s σ - r σ)^2 = s σ ^ 2 - 2 * (r σ * s σ) + r σ ^ 2 := by ring
  simp only [hp]
  rw [integral_add _ hr, integral_sub hs _, integral_const_mul, he]
  · unfold score
    ring
  · exact hrs.const_mul 2
  · exact hs.sub (hrs.const_mul 2)

theorem Posterior.score_mono (h : Posterior D μ ν r) (h' : Posterior B μ ν s) (hd : D ⊆ B) :
    score μ ν r ≤ score μ ν s := by
  rw [← sub_nonneg, ← h.increment h' hd]
  exact integral_nonneg fun _ => sq_nonneg _

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
