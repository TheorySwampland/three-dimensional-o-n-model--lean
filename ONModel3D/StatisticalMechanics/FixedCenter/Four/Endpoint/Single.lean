module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint.Projection

/-! Removing every observation after a chosen time from the tilted
branch. The projection identity also holds against a measurable set
and against any bounded measurable test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint

open MeasureTheory Finset Four.Stream
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {s Δ β t p B : ℝ} {A C D : ℂ}

theorem project_integrable (hΔ : 0 < Δ) (t : ℝ) (A C : ℂ) (j : Fin m)
    {F : ℂ → ℂ} (hF : Measurable F)
    (hi : Integrable (fun Z => q t A C Z * F Z) (law (Polar.time Δ j) (A * conj C))) :
    Integrable (fun z => q t A C (Polar.last z) * F (z j)) (Polar.law m Δ (A * conj C)) ∧
    (∫ z, q t A C (Polar.last z) * F (z j) ∂Polar.law m Δ (A * conj C)) =
      ∫ Z, q t A C Z * F Z ∂law (Polar.time Δ j) (A * conj C) := by
  have hp := Polar.steps_preserving m Δ (A * conj C)
  have he := Polar.evaluate hΔ (A * conj C) j
  have hq := (continuous_q t A C).measurable
  refine weighted_projection hp he
    ((hq.comp Polar.continuous_last.measurable).mul (hF.comp (measurable_pi_apply j)))
    (hq.mul hF) hi (integrable_q t A C Δ _) (integral_increment hΔ.le t A C)
    j (accum_update j) ?_
  intro W
  rw [q_last_split t A C j, mul_right_comm]

theorem project (hΔ : 0 < Δ) (t : ℝ) (A C : ℂ) (j : Fin m)
    {F : ℂ → ℂ} (hF : Measurable F) (hB : ∀ Z, ‖F Z‖ ≤ B) :
    (∫ z, q t A C (Polar.last z) * F (z j) ∂Polar.law m Δ (A * conj C)) =
      ∫ Z, q t A C Z * F Z ∂law (Polar.time Δ j) (A * conj C) :=
  (project_integrable hΔ t A C j hF ((integrable_q _ _ _ _ _).mul_bdd
    (c := B) hF.aestronglyMeasurable (ae_of_all _ hB))).2

theorem project_set (hΔ : 0 < Δ) (t : ℝ) (A C : ℂ) (j : Fin m)
    {S : Set ℂ} (hS : MeasurableSet S) :
    (∫ z in {z | z j ∈ S}, q t A C (Polar.last z) ∂Polar.law m Δ (A * conj C)) =
      ∫ Z in S, q t A C Z ∂law (Polar.time Δ j) (A * conj C) := by
  have h := project hΔ t A C j ((measurable_const (a := (1:ℂ))).indicator hS)
    (B := 1) (fun z => by simp only [Set.indicator]; split <;> simp)
  have hs : MeasurableSet {z : Fin m → ℂ | z j ∈ S} := (measurable_pi_apply j) hS
  rw [← integral_indicator hs, ← integral_indicator hS]
  simpa [Set.indicator, mul_ite] using h

theorem integral_last (m : ℕ) (hΔ : 0 < Δ) (t : ℝ) (A C : ℂ) :
    (∫ z, q t A C (Polar.last z) ∂Polar.law m Δ (A * conj C)) = q t A C 1 := by
  rw [pull (Polar.last_preserving m hΔ (A * conj C)) (continuous_q t A C).measurable]
  exact integral_q (by positivity) _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint
end
