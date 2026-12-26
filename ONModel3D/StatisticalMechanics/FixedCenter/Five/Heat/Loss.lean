module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Bayes
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Bregman
import Mathlib.Tactic.FunProp

/-! The observed displacement and the prediction error of the cost gradient
along the displacement segment in `centerstep/heat.md` (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set Transport

variable {ι : Type} [Fintype ι] {σ L : ℝ} {c : ℝ → ℝ}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))
variable {π : Measure ((ι → ℝ) × (ι → ℝ))} [IsProbabilityMeasure π]

/-- Displacement from the second to the first endpoint of a transport pair. -/
def displacement (u : P) : E := u.1 - u.2

/-- Posterior mean of the displacement. The velocity of the segment is its negative. -/
def drift (π : Measure P) (s σ : ℝ) (z : E) : E :=
  ∫ u, displacement u ∂post π (point s) σ z

/-- Mean cost gradient after observing a point on the segment with Gaussian noise. -/
def prediction (π : Measure P) (c : ℝ → ℝ) (s σ : ℝ) (z : E) : E :=
  fun i => ∫ u, speed c u i ∂post π (point s) σ z

/-- Squared prediction error at the given pair and reading. -/
def error (π : Measure P) (c : ℝ → ℝ) (s σ : ℝ) (u : P) (z : E) : ℝ :=
  ∑ i, (speed c u i - prediction π c s σ z i)^2

/-- Squared prediction error averaged over the pair and the fresh Gaussian noise. -/
def loss (π : Measure P) (c : ℝ → ℝ) (σ s : ℝ) : ℝ :=
  ∫ ug, error π c s σ ug.1 (read (point s) σ ug) ∂π.prod (noise ι)

theorem prediction_bound (hc : RegularCost c L) (hσ : 0 < σ)
    (π : Measure P) [IsProbabilityMeasure π] (s : ℝ) (z : E) (i : ι) :
    |prediction π c s σ z i| ≤ L := by
  have := probability_post π (continuous_point s).measurable hσ z
  have h := norm_integral_le_of_norm_le_const (μ := post π (point s) σ z)
    (f := fun u => speed c u i) (C := L) (ae_of_all _ fun _ => hc.bound _)
  simpa only [prediction, Real.norm_eq_abs, probReal_univ, mul_one] using h

theorem continuous_prediction (hc : RegularCost c L) (hσ : 0 < σ)
    (π : Measure P) [IsProbabilityMeasure π] :
    Continuous fun sz : ℝ × E => prediction π c sz.1 σ sz.2 := by
  refine continuous_pi fun i => continuous_post_mean
    (A := fun sz : ℝ × E => point sz.1)
    (fun sz => (continuous_point sz.1).measurable)
    (fun u => by unfold point; fun_prop) continuous_snd hσ ?_
  exact (integrable_const L).mono'
    ((continuous_apply i).comp hc.continuous_speed).aestronglyMeasurable
    (ae_of_all _ fun _ => hc.bound _)

theorem error_nonneg (π : Measure P) (c : ℝ → ℝ) (s σ : ℝ) (u : P) (z : E) :
    0 ≤ error π c s σ u z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_error_le (hc : RegularCost c L) (hσ : 0 < σ)
    (π : Measure P) [IsProbabilityMeasure π] (s : ℝ) (u : P) (z : E) :
    ‖error π c s σ u z‖ ≤ ∑ _i : ι, (L + L)^2 := by
  rw [Real.norm_of_nonneg (error_nonneg _ _ _ _ _ _)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((abs_sub _ _).trans (add_le_add (hc.bound _) (prediction_bound hc hσ π s z i))) _

theorem continuous_error (hc : RegularCost c L) (hσ : 0 < σ)
    (π : Measure P) [IsProbabilityMeasure π] :
    Continuous fun suz : ℝ × P × E => error π c suz.1 σ suz.2.1 suz.2.2 := by
  have h1 : Continuous fun suz : ℝ × P × E => speed c suz.2.1 :=
    hc.continuous_speed.comp (continuous_fst.comp continuous_snd)
  have h2 : Continuous fun suz : ℝ × P × E => prediction π c suz.1 σ suz.2.2 :=
    (continuous_prediction hc hσ π).comp' (f := fun suz : ℝ × P × E => (suz.1, suz.2.2))
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  unfold error
  exact continuous_finsetSum _ fun i _ =>
    (((continuous_apply i).comp h1).sub ((continuous_apply i).comp h2)).pow _

omit [Fintype ι] in
theorem continuous_read_point :
    Continuous fun sug : ℝ × P × E => read (point sug.1) σ sug.2 := by
  unfold read point
  fun_prop

theorem continuous_loss (hc : RegularCost c L) (hσ : 0 < σ)
    (π : Measure P) [IsProbabilityMeasure π] : Continuous (loss π c σ) := by
  have h : Continuous fun sug : ℝ × P × E =>
      error π c sug.1 σ sug.2.1 (read (point sug.1) σ sug.2) :=
    (continuous_error hc hσ π).comp' (f := fun sug : ℝ × P × E =>
      (sug.1, sug.2.1, read (point sug.1) σ sug.2))
      (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk continuous_read_point))
  refine continuous_of_dominated (F := fun s (ug : P × E) =>
      error π c s σ ug.1 (read (point s) σ ug))
    (fun s => (h.comp' (f := fun ug => (s, ug))
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun s => ae_of_all _ fun ug => norm_error_le hc hσ π s ug.1 (read (point s) σ ug))
    (integrable_const _) (ae_of_all _ fun ug => ?_)
  exact h.comp' (f := fun s => (s, ug)) (continuous_id.prodMk continuous_const)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
