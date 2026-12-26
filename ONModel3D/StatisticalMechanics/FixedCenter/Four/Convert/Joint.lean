module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert.Conditional

/-! Both observation schemes use the original spin prior and Lebesgue
measure for the complex coordinates. The discrete marginal agrees
exactly with the single-time scheme. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert

open Finset MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E)

theorem path_preserving (m : ℕ) (hΔ : 0 < Δ) :
    MeasurePreserving (G.path Δ) (G.law m Δ)
      (((Stream.reference N V E).prod volume).withDensity fun z =>
        ENNReal.ofReal (G.pathDensity Δ z)) :=
  lift G (f := fun q W => (G.path (m := m) Δ (q,W)).2)
    (continuous_path G m Δ).snd.measurable (continuous_path_product G m Δ).measurable
    (conditional_path G m hΔ)

theorem scatter_preserving (hs : 0 < s) :
    MeasurePreserving (G.scatter s) (G.snap s)
      (((Stream.reference N V E).prod volume).withDensity fun z =>
        ENNReal.ofReal (G.sceneDensity s z)) :=
  lift G (f := fun q x => G.Z q s x)
    (continuous_scatter G s).snd.measurable (continuous_scene_product G s).measurable
    (conditional_scene G hs)

theorem time_pos (hΔ : 0 < Δ) (j : Fin m) : 0 < Polar.time Δ j :=
  mul_pos (by positivity) hΔ

def evaluate (j : Fin m) (z : Path N V E m) : Scene N V E :=
  (z.1, fun i => z.2 i j)

omit [Fintype V] [Fintype E] in
theorem evaluate_path (j : Fin m) (Δ : ℝ) (ω : World N V E m) :
    evaluate j (G.path Δ ω) = G.scatter (Polar.time Δ j) (now ω (j.val+1)) := rfl

omit [Fintype V] [Fintype E] in
theorem continuous_evaluate (j : Fin m) : Continuous (evaluate (N := N) (V := V) (E := E) j) :=
  continuous_fst.prodMk (continuous_pi fun i =>
    (continuous_apply j).comp ((continuous_apply i).comp continuous_snd))

theorem evaluate_preserving (hΔ : 0 < Δ) (j : Fin m) :
    MeasurePreserving (evaluate j)
      (((Stream.reference N V E).prod volume).withDensity fun z : Path N V E m =>
        ENNReal.ofReal (G.pathDensity Δ z))
      (((Stream.reference N V E).prod volume).withDensity fun z =>
        ENNReal.ofReal (G.sceneDensity (Polar.time Δ j) z)) := by
  have h := (scatter_preserving G (time_pos hΔ j)).comp (now_preserving G hΔ j)
  refine ⟨(continuous_evaluate j).measurable, ?_⟩
  rw [← (path_preserving G m hΔ).map_eq, Measure.map_map (continuous_evaluate _).measurable
    (continuous_path G m Δ).measurable]
  exact h.map_eq

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert
end
