module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.WindowMean
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.WindowLower

/-! Averaging the finite-window lower bound in continuity/quenched.md, lines 29–33.
Both erasure errors are quadratic in the mark rate, with the window dependence explicit. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation

open MeasureTheory
open scoped Classical

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] (P : Perturbation N)
    {β s x B : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {U Λ : Finset Site}
    {π : Site →+ T}

theorem mean_lower (hν : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hΛ : (0 : Site) ∈ Λ) (hp : Set.InjOn π (U : Set Site)) (hs : Valid s P.c)
    (hB : 0 ≤ B) (hlin : ∀ v, |P.linear x v| ≤ B) (hmark : ∀ j v, |P.mark j v| ≤ B) :
    s * (U.card : ℝ) * P.localValue β x Λ ν - (U.card : ℝ) * s^2 *
      (2 * B * (Λ.card : ℝ) * (∑ j, P.c j) +
        2 * B * ((neighborhood Λ).card ^ 2 : ℕ) * (∑ j, P.c j)^2) ≤
      ∑ ω, mass s P.c ω * Length.logTilt ν.toMeasure (P.windowScore U s x (ω ∘ π)) := by
  refine le_trans ?_ (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (P.window_lower hν hg hΛ hs.nonneg hB hlin hmark U (ω ∘ π))
    (mass_nonneg hs.nonneg hs.coeff hs.total ω))
  have factor (K : ℝ) (F : (T → Option (Fin 3)) → ℝ) :
      (∑ ω, mass s P.c ω * (K * F ω)) = K * ∑ ω, mass s P.c ω * F ω := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [Function.comp_apply, mul_sub, Finset.sum_sub_distrib]
  rw [P.window_mean, factor, factor, sum_mass_window_nonempty]
  have hc := mul_le_mul_of_nonneg_left (sum_mass_window_nonisolated_le Λ hp hs)
    (mul_nonneg zero_le_two hB)
  linarith only [hc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation
end
