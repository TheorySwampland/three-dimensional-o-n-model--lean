module

public import ONModel3D.StatisticalMechanics.CenterPlane.ConditionalGram
import MaximalCorrelation.Covariance
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.Ring

/-! Conditional Cauchy–Schwarz and its equality case, center-plane/short.md,
lines 56–61. Centering by all rational constants first allows the final
choice of the conditional mean separately at each configuration. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (sq_le_of_quadratic)

variable {N : ℕ+} {μ : ProbabilityMeasure (SpinConfiguration N)} {k : Fin 3}
    {F G : C(SpinConfiguration N, ℝ)}

theorem conditional_schwarz (hr : Reflects k μ) (hp : Positive k μ)
    (hF : DependsOn (⇑F) {x : Site | 0 ≤ x k})
    (hG : DependsOn (⇑G) {x : Site | 0 ≤ x k}) :
    ∀ᵐ σ ∂μ.toMeasure, gram μ k F G σ ^ 2 ≤ gram μ k F F σ * gram μ k G G σ := by
  filter_upwards [conditional_gram hr hp hF hG] with σ hσ
  rw [mul_comm]
  apply sq_le_of_quadratic
  intro t
  exact (hσ t).trans_eq (by ring)

theorem gram_one (μ : ProbabilityMeasure (SpinConfiguration N)) (k : Fin 3)
    (F : C(SpinConfiguration N, ℝ)) :
    gram μ k F 1 = μ.toMeasure[⇑F | observed N (plane k)] := by
  have he : F * reflected k 1 = F := by
    ext σ
    simp only [ContinuousMap.mul_apply, reflected_apply, ContinuousMap.one_apply, mul_one]
  rw [gram, he]

private theorem gram_unit (μ : ProbabilityMeasure (SpinConfiguration N)) (k : Fin 3) :
    gram μ k 1 1 = fun _ => 1 := by
  rw [gram_one]
  exact condExp_const (observed_le N (plane k)) (1 : ℝ)

theorem sq_condExp_le_gram (hr : Reflects k μ) (hp : Positive k μ)
    (hF : DependsOn (⇑F) {x : Site | 0 ≤ x k}) :
    ∀ᵐ σ ∂μ.toMeasure, (μ.toMeasure[⇑F | observed N (plane k)] σ) ^ 2 ≤ gram μ k F F σ := by
  have h1 : DependsOn (⇑(1 : C(SpinConfiguration N, ℝ))) {x : Site | 0 ≤ x k} :=
    fun _ _ _ => rfl
  simpa only [gram_unit, gram_one μ k F, mul_one] using conditional_schwarz hr hp hF h1

private theorem gram_sub_const (μ : ProbabilityMeasure (SpinConfiguration N)) (k : Fin 3)
    (F G : C(SpinConfiguration N, ℝ)) (t : ℝ) :
    gram μ k F (G - ContinuousMap.const _ t) =ᵐ[μ.toMeasure]
      gram μ k F G - t • gram μ k F 1 := by
  have he : ⇑(F * reflected k (G - ContinuousMap.const (SpinConfiguration N) t)) =
      ⇑(F * reflected k G) - t • ⇑F := by
    funext σ
    simp only [ContinuousMap.mul_apply, reflected_apply, ContinuousMap.sub_apply,
      ContinuousMap.const_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, mul_comm t]
  have hi (A : C(SpinConfiguration N, ℝ)) : Integrable (⇑A) μ.toMeasure :=
    A.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [gram_one]
  unfold gram
  rw [he]
  exact (condExp_sub (hi _) ((hi _).smul t) _).trans
    (Filter.EventuallyEq.rfl.sub (condExp_smul t _ _))

theorem gram_eq_of_sq_eq (hr : Reflects k μ) (hp : Positive k μ)
    (hF : DependsOn (⇑F) {x : Site | 0 ≤ x k})
    (hG : DependsOn (⇑G) {x : Site | 0 ≤ x k}) :
    ∀ᵐ σ ∂μ.toMeasure, (μ.toMeasure[⇑F | observed N (plane k)] σ) ^ 2 = gram μ k F F σ →
      gram μ k F G σ = (μ.toMeasure[⇑F | observed N (plane k)] σ) *
        (μ.toMeasure[⇑G | observed N (plane k)] σ) := by
  have swap (A B : C(SpinConfiguration N, ℝ)) :
      gram μ k A B =ᵐ[μ.toMeasure] gram μ k B A := hr.condExp_swap A B
  have bound (s : ℝ) : ∀ᵐ σ ∂μ.toMeasure,
      (gram μ k F G σ - s * gram μ k G 1 σ) ^ 2 ≤ gram μ k G G σ *
        (gram μ k F F σ - s * gram μ k F 1 σ - s * (gram μ k F 1 σ - s)) := by
    let H := F - ContinuousMap.const _ s
    have hH : DependsOn (⇑H) {x : Site | 0 ≤ x k} := by
      intro σ τ he
      simp only [H, ContinuousMap.sub_apply, ContinuousMap.const_apply, hF he]
    filter_upwards [conditional_schwarz hr hp hG hH, gram_sub_const μ k G F s,
      gram_sub_const μ k H F s, gram_sub_const μ k F F s, gram_sub_const μ k 1 F s,
      swap G F, swap H F, swap H 1, swap 1 F] with σ hσ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    change gram μ k G H σ = _ at h₁
    change gram μ k H H σ = _ at h₂
    change gram μ k F H σ = _ at h₃
    change gram μ k 1 H σ = _ at h₄
    rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, h₅, h₆, h₃, Pi.smul_apply, Pi.smul_apply,
      h₇, h₄] at hσ
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h₈, gram_unit, mul_one] using hσ
  filter_upwards [ae_all_iff.mpr fun s : ℚ => bound s] with σ hσ
  have hall : ∀ s : ℝ,
      (gram μ k F G σ - s * gram μ k G 1 σ) ^ 2 ≤ gram μ k G G σ *
        (gram μ k F F σ - s * gram μ k F 1 σ - s * (gram μ k F 1 σ - s)) :=
    isClosed_property Rat.denseRange_cast (isClosed_le (by fun_prop) (by fun_prop)) hσ
  rw [← gram_one, ← gram_one μ k G]
  intro he
  have h := hall (gram μ k F 1 σ)
  rw [← he, sub_self, mul_zero, sub_zero, sq (gram μ k F 1 σ), sub_self, mul_zero] at h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
