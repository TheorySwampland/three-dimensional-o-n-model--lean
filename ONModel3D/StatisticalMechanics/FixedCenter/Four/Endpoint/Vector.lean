module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint.Product

/-! A bounded measurable test may depend jointly on every branch
observation at the chosen time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint

open MeasureTheory Finset Four.Stream
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {s Δ β t p B : ℝ} {A C D : ℂ}

variable {N : ℕ+} {V E : Type} [Fintype E] (G : Graph N V E) (u : E → ℝ) (r : Base N V E)

theorem measurable_mark : Measurable (mark G u r) :=
  ((continuous_sceneBoost G u).comp (continuous_const.prodMk continuous_id)).measurable

theorem measurable_history (m : ℕ) :
    Measurable (fun z : Branch E → Fin m → ℂ => G.boost u (r,z)) :=
  ((continuous_boost G m u).comp (continuous_const.prodMk continuous_id)).measurable

theorem project_mark_integrable (hΔ : 0 < Δ) (j : Fin m)
    {F : (Branch E → ℂ) → ℂ} (hF : Measurable F)
    (hi : Integrable (fun Z => mark G u r Z * F Z) (scene G r (Polar.time Δ j))) :
    Integrable (fun z => G.boost u (r,z) * F (atTime j z)) (history G r m Δ) ∧
    (∫ z, G.boost u (r,z) * F (atTime j z) ∂history G r m Δ) =
      ∫ Z, mark G u r Z * F Z ∂scene G r (Polar.time Δ j) := by
  have he := atTime_preserving G r hΔ j
  refine weighted_projection (accumulate_preserving G r m Δ) he
    ((measurable_history G u r m).mul (hF.comp he.measurable))
    ((measurable_mark G u r).mul hF) hi (integrable_steps G u r Δ)
    (integral_steps G u r hΔ.le) j (atTime_update j) ?_
  intro W
  rw [mark_split G u r j, mul_right_comm]

theorem project_mark (hΔ : 0 < Δ) (j : Fin m)
    {F : (Branch E → ℂ) → ℂ} (hF : Measurable F) (hB : ∀ Z, ‖F Z‖ ≤ B) :
    (∫ z, G.boost u (r,z) * F (fun i => z i j)
      ∂Measure.pi fun i : Branch E => Polar.law m Δ (G.drift r i)) =
      ∫ Z, mark G u r Z * F Z ∂Measure.pi fun i => law (Polar.time Δ j) (G.drift r i) :=
  (project_mark_integrable G u r hΔ j hF ((integrable_at G u r _).mul_bdd
    (c := B) hF.aestronglyMeasurable (ae_of_all _ hB))).2

theorem project_mesh (hΔ : 0 < Δ) (j : Fin m)
    {F : (Branch E → ℂ) → ℂ} (hF : Measurable F) (hB : ∀ Z, ‖F Z‖ ≤ B) :
    (∫ W, G.boost u (G.path Δ (r,W)) * F (fun i => (G.path Δ (r,W)).2 i j)
      ∂Mesh.law m (Index E) Δ) =
      ∫ x, mark G u r (G.Z r (Polar.time Δ j) x) * F (G.Z r (Polar.time Δ j) x)
        ∂Mesh.step (Index E) (Polar.time Δ j) := by
  have hp := pull (Convert.branch_preserving G m Δ r)
    ((measurable_history G u r m).mul (hF.comp (atTime_preserving G r hΔ j).measurable))
  have hz := pull (Convert.Z_preserving G (Polar.time Δ j) r)
    ((measurable_mark G u r).mul hF)
  exact hp.trans ((project_mark G u r hΔ j hF hB).trans hz.symm)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint
end
