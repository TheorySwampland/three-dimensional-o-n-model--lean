module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Original
import Mathlib.Tactic.FunProp

/-! Pairing an integrable test of the original table with a fresh, bounded
posterior observable. The latter may be averaged out at its own reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica

open MeasureTheory ProbabilityTheory Set Heat
open Linear (replica)

variable {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "E" => (ι → ℝ)
variable {σ : ℝ} {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
variable {F v : (ι → ℝ) → ℝ} {G : ℝ}

omit [Fintype ι] in
theorem bounded_integrable (μ : Measure E) [IsProbabilityMeasure μ] (hv : Measurable v)
    (hG : ∀ x, |v x| ≤ G) : Integrable v μ :=
  (integrable_const G).mono' hv.aestronglyMeasurable (ae_of_all _ fun _ => hG _)

theorem integrable_pair (b : κ → Bool) (hσ : 0 < σ) (a : Option κ)
    (hF : Integrable F μ) (hv : Measurable v) (hG : ∀ x, |v x| ≤ G) :
    Integrable (fun u => F (replica u.1 none) * v (replica u.1 a)) (law μ b σ) := by
  have hm : Measurable (fun u : Sample κ ι => v (replica u.1 a)) :=
    hv.comp ((measurable_replica a).comp measurable_fst)
  exact (integrable_replica b hσ none hF).mul_bdd (c := G) hm.aestronglyMeasurable
    (ae_of_all _ fun _ => hG _)

theorem integral_conditional_pair (b : κ → Bool) (hσ : 0 < σ) (j : κ)
    (hF : Integrable F μ) (hv : Integrable v μ) (A : Signal ι) :
    (∫ x, F (replica x none) * v (replica x (some j)) ∂conditional μ b σ A) =
      (∫ x, F x ∂post μ id σ A.1) *
        ∫ y, v y ∂post μ id (scale b σ (some j)) (reading b A (some j)) := by
  have hm := (measurable_replica (ι := ι) (κ := κ) none).prodMk (measurable_replica (some j))
  have he := conditional_map_pair μ b hσ A none (some j) (by simp)
  rw [scale_none, reading_none] at he
  have := probability_post μ measurable_id hσ A.1
  have := probability_post μ measurable_id (scale_pos b hσ (some j)) (reading b A (some j))
  have hi := (integrable_post measurable_id hσ A.1 hF).mul_prod
    (integrable_post measurable_id (scale_pos b hσ (some j)) (reading b A (some j)) hv)
  rw [← integral_prod_mul, ← he,
    integral_map hm.aemeasurable (f := fun xy => F xy.1 * v xy.2)
      (by rw [he]; exact hi.aestronglyMeasurable)]

theorem continuous_mean (μ : Measure E) [IsProbabilityMeasure μ] (hv : Integrable v μ)
    (hσ : 0 < σ) :
    Continuous fun z => ∫ x, v x ∂post μ id σ z :=
  continuous_post_mean (A := fun _ : E => id) (fun _ => measurable_id)
    (fun _ => continuous_const) continuous_id hσ hv

theorem mean_bound (μ : Measure E) [IsProbabilityMeasure μ] (hG : ∀ x, |v x| ≤ G)
    (hσ : 0 < σ) (z : E) : |∫ x, v x ∂post μ id σ z| ≤ G := by
  have := probability_post μ measurable_id hσ z
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := post μ id σ z)
      (f := v) (C := G) (ae_of_all _ fun _ => hG _))

theorem integrable_mean_direct (hF : Integrable F μ) (hv : Measurable v)
    (hG : ∀ x, |v x| ≤ G) (hσ : 0 < σ) :
    Integrable (fun u => F u.1 * ∫ x, v x ∂post μ id σ u.2) (direct μ σ) := by
  have hi : Integrable (fun u => F u.1) (direct μ σ) := by
    have h : Integrable F ((direct μ σ).map Prod.fst) := by rw [direct_fst]; exact hF
    exact h.comp_measurable measurable_fst
  have hm := (continuous_mean μ (bounded_integrable μ hv hG) hσ).measurable
  exact hi.mul_bdd (c := G) (hm.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun _ => mean_bound μ hG hσ _)

theorem integral_conditional_none (b : κ → Bool) (hσ : 0 < σ)
    (hF : Integrable F μ) (A : Signal ι) :
    (∫ x, F (replica x none) ∂conditional μ b σ A) = ∫ x, F x ∂post μ id σ A.1 := by
  have he := conditional_map_replica μ b hσ A none
  rw [scale_none, reading_none] at he
  rw [← he, integral_map (measurable_replica none).aemeasurable
    (f := F) (by rw [he]; exact (integrable_post measurable_id hσ A.1 hF).aestronglyMeasurable)]

/-- Integrate out a fresh replica at either reading, keeping the test of the original
table unchanged. -/
theorem integral_pair (b : κ → Bool) (hσ : 0 < σ) (j : κ)
    (hF : Integrable F μ) (hv : Measurable v) (hG : ∀ x, |v x| ≤ G) :
    (∫ u, F (replica u.1 none) * v (replica u.1 (some j)) ∂law μ b σ) =
      ∫ xg, F xg.1 *
        (∫ y, v y ∂post μ id (scale b σ (some j)) (read id (scale b σ (some j)) xg))
        ∂μ.prod (noise ι) := by
  let τ := scale b σ (some j)
  let H (u : E × E) := F u.1 * ∫ y, v y ∂post μ id τ u.2
  let X : Sample κ ι → E × E := fun u => (replica u.1 none, reading b u.2 (some j))
  have hX : Measurable X := ((measurable_replica _).comp measurable_fst).prodMk
    ((continuous_reading _ _).measurable.comp measurable_snd)
  have he : (law μ b σ).map X = direct μ τ := map_original_reading μ b hσ _
  have hi : Integrable H (direct μ τ) := integrable_mean_direct hF hv hG (scale_pos b hσ _)
  have hj : Integrable H ((law μ b σ).map X) := he.symm ▸ hi
  calc
    _ = ∫ u, H (X u) ∂law μ b σ := by
      erw [integral_law b hσ (integrable_pair b hσ (some j) hF hv hG),
        integral_law b hσ (hj.comp_measurable hX)]
      refine integral_congr_ae ?_
      filter_upwards with A
      simp only [Function.comp_apply, H, X, integral_mul_const]
      rw [integral_conditional_pair b hσ j hF (bounded_integrable μ hv hG),
        integral_conditional_none b hσ hF]
    _ = ∫ u, H u ∂direct μ τ := by
      rw [← integral_map hX.aemeasurable hj.aestronglyMeasurable, he]
    _ = _ := integral_map (measurable_fst.prodMk (measurable_read measurable_id _)).aemeasurable
      hi.aestronglyMeasurable

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica
end
