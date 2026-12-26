module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint.Aggregate

/-! For each fixed moment order the central Gaussian tail absorbs the
terminal factor for all sufficiently short meshes. This holds with no
restriction on the number of observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint

open MeasureTheory Finset Four.Stream
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {s Δ β t p B : ℝ} {A C D : ℂ}

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] (G : Graph N V E) {u : E → ℝ}

theorem integrable_reading {X : Type} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    (hu : ∀ e, |u e| ≤ 1) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hb : cost p * s ≤ 1/(16*G.β)) {f : Base N V E → X → Branch E → ℂ}
    (hP : ∀ r, MeasurePreserving (f r) ν (scene G r s))
    {F : Base N V E × X → ℂ} (hm : Measurable F)
    (he : ∀ r x, F (r,x) = mark G u r (f r x)) :
    Integrable (fun z => ‖F z‖ ^ p) (G.pool.prod ν) := by
  refine integrable_joint (hm.norm.pow_const p)
    (fun _ => Real.rpow_nonneg (norm_nonneg _) _) ?_ (pool_cover G hb) ?_
  · intro r
    simp only [he]
    exact (hP r).integrable_comp_of_integrable (integrable_mark_moment G r u s p)
  intro r
  have h := integral_map (μ := ν) (hP r).measurable.aemeasurable
    (((measurable_mark G u r).norm.pow_const p).aestronglyMeasurable)
  rw [(hP r).map_eq] at h
  simp only [he]
  exact h.symm.trans_le (mark_moment_le G r hu hp hs)

theorem integrable_scene_moment (hu : ∀ e, |u e| ≤ 1) (hp : 0 ≤ p)
    (hs : 0 ≤ s) (hb : cost p * s ≤ 1/(16*G.β)) :
    Integrable (fun x => ‖sceneBoost G u (G.scatter s x)‖ ^ p) (G.snap s) :=
  integrable_reading G hu hp hs hb (f := fun r x => G.Z r s x)
    (Convert.Z_preserving G s)
    ((continuous_sceneBoost G u).comp (Convert.continuous_scatter G s)).measurable
    (fun _ _ => rfl)

theorem integrable_path_moment (hu : ∀ e, |u e| ≤ 1) (hp : 0 ≤ p)
    (hΔ : 0 < Δ) (hb : cost p * (m*Δ) ≤ 1/(16*G.β)) :
    Integrable (fun ω => ‖G.boost u (G.path Δ ω)‖ ^ p) (G.law m Δ) :=
  integrable_reading G hu hp (by positivity) hb
    (f := fun r W => final (G.path (m := m) Δ (r,W)).2)
    (fun r => (final_preserving G r m hΔ).comp (Convert.branch_preserving G m Δ r))
    ((continuous_boost G m u).comp (Convert.continuous_path G m Δ)).measurable
    (fun _ _ => rfl)

theorem integrable_sceneBoost (hu : ∀ e, |u e| ≤ 1)
    (hs : 0 < s) (hb : cost 1 * s ≤ 1/(16*G.β)) :
    Integrable (fun x => sceneBoost G u (G.scatter s x)) (G.snap s) := by
  have hm := (continuous_sceneBoost G u).comp (Convert.continuous_scatter G s)
  apply (integrable_norm_iff hm.aestronglyMeasurable).mp
  simpa only [Real.rpow_one, Function.comp_apply] using
    integrable_scene_moment G hu zero_le_one hs.le hb

theorem integrable_boost (hu : ∀ e, |u e| ≤ 1)
    (hΔ : 0 < Δ) (hb : cost 1 * (m*Δ) ≤ 1/(16*G.β)) :
    Integrable (fun ω => G.boost u (G.path Δ ω)) (G.law m Δ) := by
  have hm := (continuous_boost G m u).comp (Convert.continuous_path G m Δ)
  apply (integrable_norm_iff hm.aestronglyMeasurable).mp
  simpa only [Real.rpow_one, Function.comp_apply] using
    integrable_path_moment G hu zero_le_one hΔ hb

omit [Fintype V] [Fintype E] in
theorem time_small (hp : 0 ≤ p) (hΔ : 0 < Δ) (hb : cost p * (m*Δ) ≤ B) (j : Fin m) :
    cost p * Polar.time Δ j ≤ B := by
  have h : (j.val:ℝ) + 1 ≤ (m:ℝ) := by exact_mod_cast j.isLt
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hΔ.le)
    (cost_nonneg hp)).trans hb

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint
end
