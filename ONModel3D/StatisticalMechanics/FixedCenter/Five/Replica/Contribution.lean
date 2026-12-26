module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Direction
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Pair

/-! The mean pairing at the original copy is unconditioned. For a fresh copy
it is evaluated with the forecast from the assigned reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica

open MeasureTheory ProbabilityTheory Set Heat
open Linear (replica orientation displacement)
open Coordinate (encode)

variable {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "E" => (ι → ℝ)
variable {σ : ℝ} {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
variable {F v g : (ι → ℝ) → ι → ℝ} {G : ℝ}

theorem integrable_forecast_product (hσ : 0 < σ)
    (hF : ∀ i, Integrable (fun x => F x i) μ)
    (hv : Measurable v) (hG : ∀ x i, |v x i| ≤ G) (i : ι) :
    Integrable (fun u => F u.1 i * forecast μ id v σ (read id σ u) i)
      (μ.prod (noise ι)) := by
  have hi := integrable_mean_direct (hF i) ((measurable_pi_apply i).comp hv)
    (G := G) (fun x => hG x i) hσ
  exact hi.comp_measurable (measurable_fst.prodMk (measurable_read measurable_id σ))

theorem integral_contribution_some (b : κ → Bool) (hσ : 0 < σ) (j : κ)
    (hF : ∀ i, Integrable (fun x => F x i) μ)
    (hv : Measurable v) (hG : ∀ x i, |v x i| ≤ G) :
    (∫ u, contribution F v u.1 (some j) ∂law μ b σ) = pairing μ F v (scale b σ (some j)) := by
  have hi (i : ι) := integrable_pair b hσ (some j) (hF i) ((measurable_pi_apply i).comp hv)
    (G := G) (fun x => hG x i)
  have hj := integrable_forecast_product (scale_pos b hσ (some j)) hF hv hG
  unfold contribution pairing
  erw [integral_finsetSum _ fun i _ => hi i, integral_finsetSum _ fun i _ => hj i]
  exact Finset.sum_congr rfl fun i _ => integral_pair b hσ j (hF i)
    ((measurable_pi_apply i).comp hv) (G := G) (fun x => hG x i)

omit [IsProbabilityMeasure μ] in
theorem integrable_original_product (hF : ∀ i, Integrable (fun x => F x i) μ)
    (hv : Measurable v) (hG : ∀ x i, |v x i| ≤ G) :
    Integrable (fun x => ∑ i, F x i * v x i) μ :=
  integrable_finsetSum _ fun i _ => (hF i).mul_bdd (c := G)
    ((measurable_pi_apply i).comp hv).aestronglyMeasurable (ae_of_all _ fun x => hG x i)

omit [IsProbabilityMeasure μ] in
theorem original_product_nonneg (hF : ∀ᵐ x ∂μ, 0 ≤ F x) (hv : ∀ᵐ x ∂μ, 0 ≤ v x) :
    0 ≤ ∫ x, ∑ i, F x i * v x i ∂μ := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hF, hv] with x hx hy
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hy i)

theorem integral_contribution_none (b : κ → Bool) (hσ : 0 < σ)
    (hF : ∀ i, Integrable (fun x => F x i) μ)
    (hv : Measurable v) (hG : ∀ x i, |v x i| ≤ G) :
    (∫ u, contribution F v u.1 none ∂law μ b σ) = ∫ x, ∑ i, F x i * v x i ∂μ :=
  integral_replica b hσ none (integrable_original_product hF hv hG).aestronglyMeasurable

/-- Profile of the expected pairings indexed by replica. -/
def profile (μ : Measure E) (F v : E → E) (b : κ → Bool) (σ : ℝ) : Option κ → ℝ
  | none => ∫ x, ∑ i, F x i * v x i ∂μ
  | some j => pairing μ F v (scale b σ (some j))

theorem integral_profile (b : κ → Bool) (hσ : 0 < σ)
    (hF : ∀ i, Integrable (fun x => F x i) μ)
    (hv : Measurable v) (hG : ∀ x i, |v x i| ≤ G) :
    (fun a => ∫ u, contribution F v u.1 a ∂law μ b σ) = profile μ F v b σ := by
  funext a
  cases a with
  | none => exact integral_contribution_none b hσ hF hv hG
  | some j => exact integral_contribution_some b hσ j hF hv hG

variable [DecidableEq ι]

theorem displacement_profile (b : κ → Bool) (hσ : 0 < σ)
    (hF : ∀ i, Integrable (fun x => F x i) μ)
    (L : Matrix (Option κ) (Option κ) ℝ) (s : ℝ)
    (hg : Measurable g) (hG : ∀ x i, |g x i| ≤ G) (r : ℝ) (d : E) :
    (∫ u, ∑ i, F (replica u.1 none) i *
      displacement L s g (encode r (fun p => d p.2) u.1) (none, i) ∂law μ b σ) =
      (L.mulVec (orientation s • profile μ F (g ∘ encode r d) b σ)) none := by
  rw [integral_displacement_pair b hσ hF L s hg hG r d,
    integral_profile b hσ hF (hg.comp (Coordinate.measurable_encode r d))
      (G := G) (fun x i => hG _ i)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica
end
