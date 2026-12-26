module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Increment
import Mathlib.Tactic.FunProp

/-! Each signal has the same law as a direct Gaussian reading of the original
table at its assigned standard deviation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica

open MeasureTheory ProbabilityTheory Set Heat

variable {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "E" => (ι → ℝ)
variable {σ : ℝ} {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]

/-- A single table paired with its Gaussian reading. -/
def direct (μ : Measure E) (σ : ℝ) : Measure (E × E) :=
  (μ.prod (noise ι)).map (fun u => (u.1, read id σ u))

theorem direct_fst (μ : Measure E) (σ : ℝ) : (direct μ σ).map Prod.fst = μ := by
  rw [direct, Measure.map_map measurable_fst
    (measurable_fst.prodMk (measurable_read measurable_id _))]
  exact (measurePreserving_fst (ν := noise ι)).map_eq

theorem direct_snd (μ : Measure E) (σ : ℝ) :
    (direct μ σ).map Prod.snd = observed μ id σ := by
  rw [direct, Measure.map_map measurable_snd
    (measurable_fst.prodMk (measurable_read measurable_id _))]
  rfl

private theorem measurable_original (ι : Type) (σ : ℝ) :
    Measurable (fun u => (u.1.1, signals (ι := ι) σ u)) :=
  (measurable_fst.comp measurable_fst).prodMk (measurable_signals _)

theorem original_fine (μ : Measure E) (σ : ℝ) :
    (original μ σ).map (fun u => (u.1, u.2.1)) = direct μ σ := by
  rw [original, Measure.map_map (show Measurable (fun u : E × Signal ι => (u.1, u.2.1)) by
    fun_prop) (measurable_original _ _)]
  let F : E × E → E × E := fun u => (u.1, read id σ u)
  have hF : Measurable F := measurable_fst.prodMk (measurable_read measurable_id _)
  change Measure.map (F ∘ Prod.fst) _ = _
  rw [← Measure.map_map hF measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  rfl

theorem original_coarse (μ : Measure E) (σ : ℝ) :
    (original μ σ).map (fun u => (u.1, u.2.2)) = direct μ (2 * σ) := by
  rw [original, Measure.map_map (show Measurable (fun u : E × Signal ι => (u.1, u.2.2)) by
    fun_prop) (measurable_original _ _)]
  let F : E × E → E × E := fun u => (u.1, u.1 + u.2)
  let V : E × E → E := fun u => σ • u.1 + (Real.sqrt 3 * σ) • u.2
  let U : E → E := fun g => (2 * σ) • g
  have hF : Measurable F := by unfold F; fun_prop
  have hV : Measurable V := by unfold V; fun_prop
  have hU : Measurable U := by unfold U; fun_prop
  have hv := Measure.map_prod_map μ ((noise ι).prod (noise ι)) measurable_id hV
  have hu := Measure.map_prod_map μ (noise ι) measurable_id hU
  have hvu : ((noise ι).prod (noise ι)).map V = (noise ι).map U := map_noise_pair ι σ
  have ha := measurePreserving_prodAssoc μ (noise ι) (noise ι)
  have he : (fun u : E × Signal ι => (u.1, u.2.2)) ∘ (fun u => (u.1.1, signals σ u)) =
      F ∘ (Prod.map id V ∘ MeasurableEquiv.prodAssoc) := by
    funext u
    exact Prod.ext rfl (add_assoc _ _ _)
  rw [he, ← Measure.map_map hF ((measurable_id.prodMap hV).comp ha.measurable),
    ← Measure.map_map (measurable_id.prodMap hV) ha.measurable, ha.map_eq, ← hv, hvu, hu,
    Measure.map_map hF (measurable_id.prodMap hU)]
  rfl

omit [Fintype κ] in
theorem original_reading (μ : Measure E) (b : κ → Bool) (σ : ℝ) (a : Option κ) :
    (original μ σ).map (fun u => (u.1, reading b u.2 a)) = direct μ (scale b σ a) := by
  by_cases h : coarse b a = true
  · simpa only [reading, scale, ite_eq_left h] using original_coarse μ σ
  · simpa only [reading, scale, ite_eq_right h] using original_fine μ σ

omit [Fintype κ] in
theorem signal_map_reading (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) (a : Option κ) :
    (signal μ σ).map (fun A => reading b A a) = observed μ id (scale b σ a) := by
  have hm := (continuous_reading (ι := ι) b a).measurable
  have hf : Measurable (fun u : E × Signal ι => (u.1, reading b u.2 a)) :=
    measurable_fst.prodMk (hm.comp measurable_snd)
  rw [signal_eq_signals μ hσ, ← map_original_signal μ σ, Measure.map_map hm measurable_snd,
    ← direct_snd, ← original_reading, Measure.map_map measurable_snd hf]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica
end
