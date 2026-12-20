module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Comparison
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.ReportedBound

/-! The finite-volume pressure upper bound in continuity/quenched.md (2).
The conditional log factors are evaluated under the actual marked law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Quenched

namespace Perturbation

open scoped Classical

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  (P : Perturbation N) {π : Site →+ T} {Λ : Finset Site} {B s : ℝ}

theorem logTilt_le_reported (β : ℝ) (hp : Set.InjOn π (neighborhood Λ : Set Site))
    (s x : ℝ) (hB : ∀ j v, |P.mark j v| ≤ B) (ω : T → Option (Fin 3)) :
    Length.logTilt (torusLaw N β π).toMeasure (P.score s x ω) ≤
      (∫ η, reported π s (P.linear x) (fun j => P.logMark β Λ (some j)) ω η
        ∂(P.law β π s x ω).toMeasure) +
        2 * B * ∑ a, nonisolatedMark (exclusion ((neighborhood Λ).image π)) ω a := by
  let D := exclusion ((neighborhood Λ).image π)
  let R := reported π s (P.linear x) (fun j => P.logMark β Λ (some j)) ω
  let A := 2 * B * ∑ a, nonisolatedMark D ω a
  let μ := (P.law β π s x ω).toMeasure
  have hi : Integrable R μ :=
    (continuous_reported π s (P.continuous_linear x)
      (fun j => P.continuous_logMark β Λ (some j)) ω).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hj : Integrable (fun η => P.score s x ω η - P.comparison β π Λ ω η) μ :=
    ((P.continuous_score s x ω).sub
      (P.continuous_comparison β π Λ ω)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have ht := logTilt_sub_le_integral_sub (torusLaw N β π).toMeasure
    (P.continuous_score s x ω) (P.continuous_comparison β π Λ ω)
  rw [P.logTilt_comparison β hp,sub_zero,← P.law_toMeasure] at ht
  refine ht.trans ((integral_mono hj (hi.add (integrable_const A))
    (P.score_sub_comparison_le β π Λ s x hB ω)).trans_eq ?_)
  change (∫ η, R η + A ∂μ) = (∫ η, R η ∂μ) + A
  rw [integral_add hi (integrable_const A),integral_const,probReal_univ,one_smul]

omit [DecidableEq T] in
theorem quotient_upper (β : ℝ) (hp : Set.InjOn π (neighborhood Λ : Set Site))
    (x : ℝ) (hs : Valid s P.c) (hs' : 0 < s) (hB : 0 ≤ B) (hm : ∀ j v, |P.mark j v| ≤ B) :
    P.quotient β π s x ≤
      (∫ σ, P.linear x (σ 0) ∂(P.state β π hs x).toMeasure) +
        (∑ j, P.sample β π s x j (P.logMark β Λ (some j))) +
          2 * B * ((neighborhood Λ).card ^ 2 : ℕ) * s * (∑ j, P.c j)^2 :=
  P.quotient_le_of_reported β π x hs hs' (exclusion ((neighborhood Λ).image π))
    (notMem_exclusion _) (card_exclusion_neighborhood_le Λ π) (by positivity : 0 ≤ 2*B)
    (P.continuous_linear x) (fun j => P.continuous_logMark β Λ (some j))
    (P.logTilt_le_reported β hp s x hm)

end Perturbation

end Quenched

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
