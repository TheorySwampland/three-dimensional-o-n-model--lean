module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint.Whole

/-! Projection of the complex tilt under the physical mesh law, before
any integration in the spin angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint

open MeasureTheory Finset Four.Stream
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {s Δ β t p B : ℝ} {A C D : ℂ}

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] (G : Graph N V E) {u : E → ℝ}

theorem project_world (hu : ∀ e, |u e| ≤ 1)
    (hΔ : 0 < Δ) (hb : cost 1 * (m*Δ) ≤ 1/(16*G.β)) (j : Fin m)
    {F : Scene N V E → ℂ} (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ B) :
    (∫ ω, G.boost u (G.path Δ ω) * F (Convert.evaluate j (G.path Δ ω)) ∂G.law m Δ) =
      ∫ x, sceneBoost G u (G.scatter (Polar.time Δ j) x) * F (G.scatter (Polar.time Δ j) x)
        ∂G.snap (Polar.time Δ j) := by
  have hi := (integrable_boost G hu hΔ hb).mul_bdd (c := B)
    (hF.comp ((Convert.continuous_evaluate j).comp
      (Convert.continuous_path G m Δ)).measurable).aestronglyMeasurable
    (ae_of_all _ fun _ => hB _)
  have hj := (integrable_sceneBoost G hu (Convert.time_pos hΔ j)
    (time_small zero_le_one hΔ hb j)).mul_bdd (c := B)
    (hF.comp (Convert.continuous_scatter G (Polar.time Δ j)).measurable).aestronglyMeasurable
    (ae_of_all _ fun _ => hB _)
  refine (integral_prod _ hi).trans (Eq.trans ?_ (integral_prod _ hj).symm)
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  exact project_mesh G u r hΔ j (hF.comp (measurable_prodMk_left (x := r))) (fun _ => hB _)

theorem project_world_set (hu : ∀ e, |u e| ≤ 1)
    (hΔ : 0 < Δ) (hb : cost 1 * (m*Δ) ≤ 1/(16*G.β)) (j : Fin m)
    {S : Set (Scene N V E)} (hS : MeasurableSet S) :
    (∫ ω in {ω | Convert.evaluate j (G.path Δ ω) ∈ S}, G.boost u (G.path Δ ω) ∂G.law m Δ) =
      ∫ x in {x | G.scatter (Polar.time Δ j) x ∈ S}, sceneBoost G u (G.scatter (Polar.time Δ j) x)
        ∂G.snap (Polar.time Δ j) := by
  have h := project_world G hu hΔ hb j ((measurable_const (a := (1:ℂ))).indicator hS)
    (B := 1) (fun z => by simp only [Set.indicator]; split <;> simp)
  have hp : MeasurableSet {ω : World N V E m | Convert.evaluate j (G.path Δ ω) ∈ S} :=
    ((Convert.continuous_evaluate j).comp (Convert.continuous_path G m Δ)).measurable hS
  have hs : MeasurableSet {x | G.scatter (Polar.time Δ j) x ∈ S} :=
    (Convert.continuous_scatter G (Polar.time Δ j)).measurable hS
  rw [← integral_indicator hp, ← integral_indicator hs]
  simpa [Set.indicator, mul_ite] using h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint
end
