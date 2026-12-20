module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.WindowIsolation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.LocalValue

/-! The one-site marginal of each mark gives the expected local value
in continuity/quenched.md, lines 29–33. The identities sum the readings
site by site and do not require an injective quotient on the window. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open MeasureTheory
open scoped Classical

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]

theorem sum_mass_window_nonempty (π : Site →+ T) (U : Finset Site) (s : ℝ) (c : Fin 3 → ℝ) :
    (∑ ω, mass s c ω * ∑ a ∈ U, nonemptyMark (ω (π a))) =
      (U.card : ℝ) * (s * ∑ j, c j) := by
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [sum_mass_nonemptyMark, Finset.sum_const, nsmul_eq_mul]

theorem Perturbation.window_mean (P : Perturbation N) (β : ℝ) (π : Site →+ T)
    (Λ U : Finset Site) (s x : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    (∑ ω, mass s P.c ω * (s * (U.card : ℝ) * (∫ σ, P.linear x (σ 0) ∂ν.toMeasure) +
      ∑ a ∈ U, ∫ σ, P.logMark β Λ (ω (π a)) σ ∂ν.toMeasure)) =
      s * (U.card : ℝ) * P.localValue β x Λ ν := by
  let L (k : Option (Fin 3)) := ∫ σ, P.logMark β Λ k σ ∂ν.toMeasure
  have h (a : Site) : (∑ ω, mass s P.c ω * L (ω (π a))) =
      s * ∑ j, P.c j * L (some j) := by
    rw [sum_mass_eval, Fintype.sum_option]
    simp only [chance, L, P.logMark_none, integral_zero, mul_zero, zero_add,
      Finset.mul_sum, mul_assoc]
  rw [P.localValue_apply]
  conv_lhs => simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [← Finset.sum_mul, sum_mass, one_mul, Finset.sum_comm (s := Finset.univ) (t := U)]
  simp only [h, Finset.sum_const, nsmul_eq_mul, L]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
