module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted.Bond
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert.Result

/-! Integrating the unobserved complex variables recovers the original lattice twist. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted

open Finset MeasureTheory PhaseDiagram Moderate LeeYang
open Four.Stream
open Large.Plane (localRatio)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ)

theorem pool (F : (V → Spin N) → ℂ)
    (hi : Integrable (fun q => Endpoint.mark G t q 1 * F q.1) G.pool) :
    (∫ q, Endpoint.mark G t q 1 * F q.1 ∂G.pool) =
      ∫ σ, bias G t σ * F σ ∂Record.law G.H := by
  have := Record.law_probability G.continuous_H
  rw [Graph.pool] at hi ⊢
  rw [integral_map G.continuous_start.measurable.aemeasurable hi.aestronglyMeasurable,
    integral_prod (fun x => Endpoint.mark G t (G.start x) 1 * F (G.start x).1) (hi.comp_measurable G.continuous_start.measurable)]
  refine integral_congr_ae <| ae_of_all _ fun σ => ?_
  have hmeas : Measurable (fun C => Endpoint.mark G t (σ,C) 1) := by
    have he : Measurable (fun C : Center E → ℂ => ((σ,C), (1 : Branch E → ℂ))) :=
      (measurable_const.prodMk measurable_id).prodMk measurable_const
    simpa only [Function.comp_def,Endpoint.sceneBoost] using
      (Endpoint.continuous_sceneBoost G t).measurable.comp he
  change (∫ C, Endpoint.mark G t (σ,G.μ σ + C) 1 * F σ
    ∂Measure.pi fun _ : Center E => Normal.gauss G.β 0) = _
  have he := Endpoint.pull (G.center_preserving σ) hmeas
  rw [integral_mul_const]
  exact congrArg (· * F σ) (he.trans (centers G t σ))

theorem step (hs : 0 ≤ s) (q : Base N V E) :
    (∫ x, Endpoint.mark G t q (G.Z q s x) ∂Mesh.step (Index E) s) = Endpoint.mark G t q 1 := by
  have hc : Measurable (Endpoint.mark G t q) := by
    have he : Measurable (fun y : Branch E → ℂ => (q,y)) := measurable_const.prodMk measurable_id
    simpa only [Function.comp_def,Endpoint.sceneBoost] using
      (Endpoint.continuous_sceneBoost G t).measurable.comp he
  exact (Endpoint.pull (Convert.Z_preserving G s q) hc).trans
    (Endpoint.integral_at G t q hs)

theorem steps (hΔ : 0 < Δ) (m : ℕ) (q : Base N V E) :
    (∫ W, G.boost t (G.path Δ (q,W)) ∂Mesh.law m (Index E) Δ) = Endpoint.mark G t q 1 := by
  have hc : Measurable (fun z : Branch E → Fin m → ℂ => G.boost t (q,z)) :=
    (Endpoint.continuous_boost G m t).measurable.comp (measurable_const.prodMk measurable_id)
  exact (Endpoint.pull (Convert.branch_preserving G m Δ q) hc).trans
    (Endpoint.integral_history G t q m hΔ)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted
end
