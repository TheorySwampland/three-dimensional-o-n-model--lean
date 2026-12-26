module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence.Square
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! Integrating a smooth function against the weighted divergence operator, and
the first variation of the sum of the squares of the record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence

open MeasureTheory Elliptic
open scoped ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {μ : Measure (ι → ℝ)}
  {A : ι → (ι → ℝ) → ℝ} {ρ F ψ : (ι → ℝ) → ℝ}

omit [DecidableEq ι] in
theorem smooth_observable : ContDiff ℝ ∞ (observable (ι := ι)) :=
  ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ => ℝ) i).pow 2

theorem D_observable (i : ι) (x : ι → ℝ) : D i observable x = 2 * x i := by
  have hi := HasFDerivAt.fun_sum (u := Finset.univ)
    fun j _ => (hasFDerivAt_apply (𝕜 := ℝ) j x).pow 2
  unfold D observable
  rw [hi.fderiv]
  simp [Pi.single_apply]

theorem integral_mul_L (hμ : Density μ ρ) (ha : ∀ i, ContDiff ℝ 1 (A i))
    (hF : ContDiff ℝ 1 F) (hψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) :
    ∫ x, F x * L ρ A ψ x ∂μ = ∑ i, ∫ x, D i F x * (A i x * D i ψ x) := by
  let g (i : ι) (x : ι → ℝ) := A i x * D i ψ x
  have hg (i : ι) : ContDiff ℝ 1 (g i) := (ha i).mul (c1 (smooth_D hψ i))
  have hkg (i : ι) : HasCompactSupport (g i) := (compact_D hk i).mul_left
  have hi (i : ι) : Integrable fun x => F x * D i (g i) x :=
    (hF.continuous.mul (continuous_D (hg i) i)).integrable_of_hasCompactSupport
      (compact_D (hkg i) i).mul_left
  rw [hμ.integral_mul_L]
  change -(∫ x, F x * ∑ i, D i (g i) x) = _
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => hi i, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (congrArg Neg.neg (ibp hF (hg i) (hkg i) i)).trans (neg_neg _)

theorem observable_pairing (hμ : Density μ ρ) (ha : ∀ i, ContDiff ℝ 1 (A i))
    (hψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) :
    (∫ x, observable x * L ρ A ψ x ∂μ) / 2 = ∑ i, ∫ x, x i * A i x * D i ψ x := by
  rw [integral_mul_L hμ ha (c1 smooth_observable) hψ hk, div_eq_iff (by norm_num),
    mul_comm _ 2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [D_observable]; ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence
end
