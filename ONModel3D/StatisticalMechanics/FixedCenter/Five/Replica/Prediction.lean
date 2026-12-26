module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Square

/-! Squared differences of replica velocities are exactly twice the prediction
loss at the scale of the new replica. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica

open MeasureTheory ProbabilityTheory Set Heat
open Linear (replica)

variable {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "E" => (ι → ℝ)
variable {σ : ℝ} {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
variable {v : (ι → ℝ) → ι → ℝ} {B : ℝ}

omit [Fintype ι] in
theorem integrable_sub_sq {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f g : Ω → E} (hf : Measurable f) (hg : Measurable g)
    (hF : ∀ x i, |f x i| ≤ B) (hG : ∀ x i, |g x i| ≤ B) (i : ι) :
    Integrable (fun x => (f x i - g x i)^2) P := by
  have hi := (integrable_coordinate P hf hF i).sub (integrable_coordinate P hg hG i)
  simp only [sq]
  exact hi.mul_bdd (c := B + B) hi.aestronglyMeasurable
    (ae_of_all _ fun x => (norm_sub_le _ _).trans (add_le_add (hF x i) (hG x i)))

theorem integrable_replica_sub_sq (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) (a : Option κ)
    (hv : Measurable v) (hB : ∀ x i, |v x i| ≤ B) (i : ι) :
    Integrable (fun u => (v (replica u.1 a) i - v (replica u.1 none) i)^2) (law μ b σ) := by
  have := probability_law μ b hσ
  have hm (j : Option κ) : Measurable (fun u : Sample κ ι => v (replica u.1 j)) :=
    hv.comp ((measurable_replica _).comp measurable_fst)
  exact integrable_sub_sq _ (hm a) (hm none) (fun _ => hB _) (fun _ => hB _) i

theorem integrable_prediction_sq (μ : Measure E) [IsProbabilityMeasure μ]
    (hv : Measurable v) (hB : ∀ x i, |v x i| ≤ B) (hσ : 0 < σ) (i : ι) :
    Integrable (fun u => (v u.1 i - forecast μ id v σ (read id σ u) i)^2)
      (μ.prod (noise ι)) := by
  have hm := (continuous_forecast μ measurable_id hv hB hσ).measurable
  exact integrable_sub_sq _ (hv.comp measurable_fst) (hm.comp (measurable_read measurable_id _))
    (fun _ => hB _) (fun _ => forecast_bound μ measurable_id hB hσ _) i

theorem integral_squareError (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) (j : κ)
    (hv : Measurable v) (hB : ∀ x i, |v x i| ≤ B) :
    (∫ u, ∑ i, (v (replica u.1 (some j)) i - v (replica u.1 none) i)^2 ∂law μ b σ) =
      2 * predictionLoss μ id v (scale b σ (some j)) := by
  rw [predictionLoss]
  unfold squareError
  rw [integral_finsetSum _ (fun i _ => integrable_replica_sub_sq μ b hσ (some j) hv hB i),
    integral_finsetSum _ (fun i _ =>
      integrable_prediction_sq μ hv hB (scale_pos b hσ (some j)) i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    replica_square_eq μ b hσ j (v := fun x => v x i)
      ((measurable_pi_apply i).comp hv) (fun x => hB x i)

theorem integral_squareError_le (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) (a : Option κ)
    (hv : Measurable v) (hB : ∀ x i, |v x i| ≤ B) :
    (∫ u, ∑ i, (v (replica u.1 a) i - v (replica u.1 none) i)^2 ∂law μ b σ) ≤
      2 * predictionLoss μ id v (scale b σ a) := by
  cases a with
  | none =>
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, integral_zero]
    exact mul_nonneg zero_le_two (predictionLoss_nonneg _ _ _ _)
  | some j => exact (integral_squareError μ b hσ j hv hB).le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica
end
