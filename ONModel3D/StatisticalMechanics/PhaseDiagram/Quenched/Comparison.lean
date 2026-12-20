module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.MarkKernel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.RatioProduct
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.SiteCost

/-! Normalize the isolated marks in the original torus law.
The pointwise comparison charges each remaining nonempty mark twice
its uniform log bound. See continuity/quenched.md, lines 37–49. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Quenched

open scoped Classical

namespace Perturbation

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  (P : Perturbation N) {B : ℝ}

def comparison (β : ℝ) (π : Site →+ T) (Λ : Finset Site) (ω : T → Option (Fin 3))
    (η : PeriodicConfig N T) : ℝ :=
  ∑ a with Isolated (exclusion ((neighborhood Λ).image π)) ω a,
    (P.mark (ω a) (η a) - P.logMark β Λ (ω a) (extendPeriod π (torusShift a η)))

theorem continuous_comparison (β : ℝ) (π : Site →+ T) (Λ : Finset Site)
    (ω : T → Option (Fin 3)) : Continuous (P.comparison β π Λ ω) :=
  continuous_finsetSum _ fun a _ =>
    ((P.continuous_mark (ω a)).comp (continuous_apply a)).sub
      ((P.continuous_logMark β Λ (ω a)).comp
        ((continuous_extendPeriod N π).comp (continuous_torusShift N a)))

theorem logTilt_comparison (β : ℝ) {π : Site →+ T} {Λ : Finset Site}
    (hp : Set.InjOn π (neighborhood Λ : Set Site)) (ω : T → Option (Fin 3)) :
    Length.logTilt (torusLaw N β π).toMeasure (P.comparison β π Λ ω) = 0 := by
  obtain ⟨B,_,_,hb⟩ := P.exists_bounds 0
  let I := Finset.univ.filter (Isolated (exclusion ((neighborhood Λ).image π)) ω)
  have hi : ∀ a ∈ I, Isolated (exclusion ((neighborhood Λ).image π)) ω a :=
    fun _ h => (Finset.mem_filter.mp h).2
  have he (a : T) (η : PeriodicConfig N T) :
      Real.exp (P.mark (ω a) (η a) - P.logMark β Λ (ω a) (extendPeriod π (torusShift a η))) =
        conditionalRatio β Λ (P.continuous_factor (ω a)) (P.factor_mem hb (ω a))
          (Real.exp_pos _) (extendPeriod π (torusShift a η)) := by
    rw [← P.exp_sub_logMark β Λ hb]
    simp only [extendPeriod,map_zero,torusShift,add_zero]
  have h := integral_ratio_product β hp (fun a => P.continuous_factor (ω a))
    (fun a => P.factor_mem hb (ω a)) (Real.exp_pos _) hi
  simp only [Length.logTilt,comparison,Real.exp_sum,he]
  exact (congrArg Real.log h).trans Real.log_one

theorem score_sub_comparison_le (β : ℝ) (π : Site →+ T) (Λ : Finset Site)
    (s x : ℝ) (hB : ∀ j v, |P.mark j v| ≤ B)
    (ω : T → Option (Fin 3)) (η : PeriodicConfig N T) :
    P.score s x ω η - P.comparison β π Λ ω η ≤
      reported π s (P.linear x) (fun j => P.logMark β Λ (some j)) ω η +
        2*B * ∑ a, nonisolatedMark (exclusion ((neighborhood Λ).image π)) ω a := by
  let D := exclusion ((neighborhood Λ).image π)
  rw [P.score_apply,comparison,Finset.sum_filter,← Finset.sum_sub_distrib,
    reported,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  let σ := extendPeriod π (torusShift a η)
  rw [P.logMark_sum]
  by_cases h : Isolated D ω a
  · rw [ite_eq_left h,nonisolatedMark,ite_eq_left h,mul_zero,add_zero]
    exact le_of_eq (by ring)
  rw [ite_eq_right h,sub_zero,nonisolatedMark,ite_eq_right h]
  by_cases hz : ω a = none
  · simp only [hz,P.mark_none,P.logMark_none,nonemptyMark,ite_true,mul_zero,add_zero,le_refl]
  rw [nonemptyMark,ite_eq_right hz,mul_one]
  have h₁ := (abs_le.mp (hB (ω a) (η a))).2
  have h₂ := (abs_le.mp (P.abs_logMark_le β Λ hB (ω a) σ)).1
  dsimp only [σ] at h₂
  linarith only [h₁,h₂]

end Perturbation

end Quenched

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
