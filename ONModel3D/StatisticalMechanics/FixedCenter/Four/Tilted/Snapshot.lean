module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted.Square

/-! The radial gain relative to the original observable has unit exponential moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted

open Finset MeasureTheory PhaseDiagram Moderate LeeYang
open Four.Stream
open Large.Plane (localRatio)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ)

open Large.Plane

theorem visible : Visible G.axes.ab (original G t) :=
  fun σ z => localRatio_congr t fun i => radius_place G.axes.ab σ z i

theorem transverse : Visible G.axes.cd (original G t) := by
  intro σ z
  refine localRatio_congr t fun i =>
    (sq_eq_sq₀ (radius_nonneg _) (radius_nonneg _)).mp ?_
  rw [radius_sq G.axes.ab,radius_sq G.axes.ab,
    place_other G.axes.cd σ z i G.a G.axes.ac G.axes.ad,
    place_other G.axes.cd σ z i G.b G.axes.bc G.axes.bd]

theorem original_pos (σ : V → Spin N) : 0 < original G t σ :=
  zero_lt_one.trans_le (original_ge G t σ)

variable {t}

theorem reduced_moment (ht : ∀ e, |t e| ≤ 1) (hs : 0 < s)
    (hb : Endpoint.cost 1 * s ≤ 1/(16*G.β)) :
    Five.Change.Moment (G.snap s)
      (fun x => G.gain t s x - Real.log (original G t x.1.1)) 0 := by
  have hi := Endpoint.integrable_sceneBoost G ht hs hb
  let F := fun σ => (original G t σ)⁻¹
  have hc : Continuous F := (continuous_original G t).inv₀ fun σ => (original_pos G t σ).ne'
  have he := scene G t hs hi hc (fun σ z => congrArg Inv.inv (visible G t σ z))
    (fun σ z => congrArg Inv.inv (transverse G t σ z))
  have ha : (fun σ => original G t σ * F σ) = fun _ => (1:ℝ) :=
    funext fun σ => mul_inv_cancel₀ (original_pos G t σ).ne'
  rw [ha,LayerBridge.Capacity.mean_const G.continuous_H] at he
  apply Five.Change.Moment.of_integral
  · simp only [Real.exp_sub, Real.exp_log (original_pos G t _),div_eq_mul_inv]
    exact (Lifted.integrable_gain G t hs hi).mul_bdd
      (hc.measurable.comp measurable_fst.fst).aestronglyMeasurable
      (ae_of_all _ fun x => show ‖F x.1.1‖ ≤ 1 by
        rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (original_pos G t _))]
        exact inv_le_one_of_one_le₀ (original_ge G t _))
  · simp only [Real.exp_sub,Real.exp_log (original_pos G t _),div_eq_mul_inv,Real.exp_zero]
    exact he.le

theorem moment (ht : ∀ e, |t e| ≤ 1) (hs : 0 < s)
    (hb : Endpoint.cost 1 * s ≤ 1/(16*G.β)) :
    Five.Change.Moment (G.snap s) (G.gain t s) (gain G t) :=
  Five.Change.Moment.of_integral
    (Lifted.integrable_gain G t hs (Endpoint.integrable_sceneBoost G ht hs hb))
    ((integral_scene G ht hs hb).trans (exp_gain G t).symm).le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted
end
