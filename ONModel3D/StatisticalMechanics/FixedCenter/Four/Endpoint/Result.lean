module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint.World

/-! Finite orders of integrability of the two tilt factors and the
remaining integral on the spin and center variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint

open MeasureTheory Finset Four.Stream
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {s Δ β t p B : ℝ} {A C D : ℂ}

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] (G : Graph N V E) {u : E → ℝ}

theorem memLp_sceneBoost (hu : ∀ e, |u e| ≤ 1) (hp : 0 < p)
    (hs : 0 < s) (hb : cost p * s ≤ 1/(16*G.β)) :
    MemLp (fun x => sceneBoost G u (G.scatter s x)) (ENNReal.ofReal p) (G.snap s) := by
  have hm := (continuous_sceneBoost G u).comp (Convert.continuous_scatter G s)
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hp.le]
  exact integrable_scene_moment G hu hp.le hs.le hb

theorem memLp_boost (hu : ∀ e, |u e| ≤ 1) (hp : 0 < p)
    (hΔ : 0 < Δ) (hb : cost p * (m*Δ) ≤ 1/(16*G.β)) :
    MemLp (fun ω => G.boost u (G.path Δ ω)) (ENNReal.ofReal p) (G.law m Δ) := by
  have hm := (continuous_boost G m u).comp (Convert.continuous_path G m Δ)
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hp.le]
  exact integrable_path_moment G hu hp.le hΔ hb

theorem integral_sceneBoost (hu : ∀ e, |u e| ≤ 1)
    (hs : 0 < s) (hb : cost 1 * s ≤ 1/(16*G.β)) :
    (∫ x, sceneBoost G u (G.scatter s x) ∂G.snap s) = ∫ r, mark G u r 1 ∂G.pool := by
  refine (integral_prod _ (integrable_sceneBoost G hu hs hb)).trans ?_
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  exact (pull (Convert.Z_preserving G s r) (measurable_mark G u r)).trans
    (integral_at G u r hs.le)

theorem integral_boost (hu : ∀ e, |u e| ≤ 1)
    (hΔ : 0 < Δ) (hb : cost 1 * (m*Δ) ≤ 1/(16*G.β)) :
    (∫ ω, G.boost u (G.path Δ ω) ∂G.law m Δ) = ∫ r, mark G u r 1 ∂G.pool := by
  refine (integral_prod _ (integrable_boost G hu hΔ hb)).trans ?_
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  exact (pull (Convert.branch_preserving G m Δ r) (measurable_history G u r m)).trans
    (integral_history G u r m hΔ)

theorem integrable_initial (hu : ∀ e, |u e| ≤ 1) : Integrable (fun r => mark G u r 1) G.pool := by
  have hb : cost 1 * ((0:ℕ) * (1:ℝ)) ≤ 1/(16*G.β) := by
    rw [Nat.cast_zero, zero_mul, mul_zero]
    have := G.pos
    positivity
  have hi := (integrable_boost G hu one_pos hb).integral_prod_left
  refine hi.congr (ae_of_all _ fun r => ?_)
  exact (pull (Convert.branch_preserving G 0 1 r) (measurable_history G u r 0)).trans
    (integral_history G u r 0 one_pos)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint
end
