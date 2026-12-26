module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint.Table

/-! The relative weight of the terminal sample splits into a prefix
weight and independent mean-one factors indexed by the future times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint

open MeasureTheory Finset Four.Stream
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {s Δ β t p B : ℝ} {A C D : ℂ}

variable {N : ℕ+} {V E : Type} [Fintype E] (G : Graph N V E) (u : E → ℝ) (r : Base N V E)

theorem integrable_mark (s : ℝ) (a : Branch E → ℂ) :
    Integrable (mark G u r) (Measure.pi fun i => Normal.gauss s (a i)) := by
  rw [show mark G u r = _ from funext (mark_eq G u r)]
  exact Integrable.fintype_prod fun i => integrable_q _ _ _ _ _

theorem integrable_at (s : ℝ) : Integrable (mark G u r) (scene G r s) :=
  integrable_mark G u r s _

theorem integrable_steps (s : ℝ) : Integrable (mark G u r) (steps G r s) :=
  integrable_mark G u r s _

theorem integrable_history (m : ℕ) (hΔ : 0 < Δ) :
    Integrable (fun z => G.boost u (r,z)) (history G r m Δ) :=
  (final_preserving G r m hΔ).integrable_comp_of_integrable (integrable_at G u r _)

theorem integral_steps (hs : 0 ≤ s) :
    (∫ x, mark G u r x ∂steps G r s) = 1 := by
  simp only [mark_eq]
  rw [steps, integral_fintype_prod_eq_prod
    (fun i => q (bias u i) (vertex G r i) (center r i))]
  exact prod_eq_one fun i _ => integral_increment hs _ _ _

theorem integral_at (hs : 0 ≤ s) :
    (∫ x, mark G u r x ∂scene G r s) = mark G u r 1 := by
  simp only [mark_eq]
  rw [scene, integral_fintype_prod_eq_prod
    (fun i => q (bias u i) (vertex G r i) (center r i))]
  exact prod_congr rfl fun i _ => integral_q hs _ _ _

theorem integral_history (m : ℕ) (hΔ : 0 < Δ) :
    (∫ z, G.boost u (r,z) ∂history G r m Δ) = mark G u r 1 :=
  (pull (final_preserving G r m hΔ)
    (f := mark G u r) ((continuous_sceneBoost G u).comp
      (continuous_const.prodMk continuous_id)).measurable).trans
    (integral_at G u r (by positivity))

omit [Fintype E] in
theorem atTime_update (j i : Fin m) (hi : ¬i ≤ j) (W : Fin m → Branch E → ℂ)
    (x : Branch E → ℂ) :
    atTime j (accumulate (Function.update W i x)) = atTime j (accumulate W) := by
  funext k
  have he : (fun l => Function.update W i x l k) =
      Function.update (fun l => W l k) i (x k) := by
    funext l
    by_cases hl : l = i
    · subst l
      simp
    simp [hl]
  unfold atTime accumulate
  rw [he, accum_update j i hi]

theorem mark_split (j : Fin m) (W : Fin m → Branch E → ℂ) :
    G.boost u (r, accumulate W) =
      mark G u r (atTime j (accumulate W)) * ∏ l : Fin m with ¬l ≤ j, mark G u r (W l) := by
  change mark G u r (final (accumulate W)) = _
  simp only [mark_eq, final, atTime, accumulate, q_last_split _ _ _ j, prod_mul_distrib]
  rw [prod_comm (s := univ) (t := univ.filter (fun l : Fin m => ¬l ≤ j))]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint
end
