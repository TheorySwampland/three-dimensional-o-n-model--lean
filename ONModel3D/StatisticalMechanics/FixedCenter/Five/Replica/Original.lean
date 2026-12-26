module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Marginal
import Mathlib.Tactic.FunProp

/-! The original table retains the joint law of both successive readings, even
when some replicas use only the coarser one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica

open MeasureTheory ProbabilityTheory Set Heat
open Linear (replica)
open scoped ENNReal

variable {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "E" => (ι → ℝ)
variable {σ : ℝ} {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]

/-- Append the coarse observation to a fine one. -/
def append (σ : ℝ) (z g : E) : Signal ι := (z, z + (Real.sqrt 3 * σ) • g)

omit [Fintype ι] in
theorem measurable_append (σ : ℝ) :
    Measurable fun zg : E × E => append σ zg.1 zg.2 := by
  unfold append
  fun_prop

omit [Fintype ι] in
theorem measurable_append_pair (σ : ℝ) :
    Measurable fun u : (E × E) × E => (u.1.1, append σ u.1.2 u.2) := by
  unfold append
  fun_prop

theorem original_eq_map (μ : Measure E) (σ : ℝ) :
    original μ σ = ((direct μ σ).prod (noise ι)).map
      (fun u => (u.1.1, append σ u.1.2 u.2)) := by
  have h := (measurable_fst.prodMk (measurable_read (measurable_id (α := E)) σ))
  have he := Measure.map_prod_map (μ.prod (noise ι)) (noise ι) h measurable_id
  rw [Measure.map_id] at he
  rw [direct, he, Measure.map_map (measurable_append_pair σ) (h.prodMap measurable_id)]
  rfl

theorem lintegral_original (μ : Measure E) [IsProbabilityMeasure μ] (hσ : 0 < σ)
    {F : E × Signal ι → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u, F u ∂original μ σ) =
      ∫⁻ A, ∫⁻ x, F (x, A) ∂post μ id σ A.1 ∂signal μ σ := by
  have h1 : Measurable (fun u : (E × E) × E => F (u.1.1, append σ u.1.2 u.2)) :=
    hF.comp (measurable_append_pair σ)
  have h2 := h1.lintegral_prod_right' (ν := noise ι)
  have h3 := measurable_lintegral_post μ σ measurable_fst hF
  have h4 : Measurable fun u : E × E =>
      ∫⁻ x, F (x, append σ u.1 u.2) ∂post μ id σ u.1 := by
    have h := h3.comp (measurable_append σ)
    exact h
  rw [original_eq_map μ σ, lintegral_map hF (measurable_append_pair σ),
    lintegral_prod _ h1.aemeasurable, lintegral_direct μ hσ h2, signal_eq_map μ hσ,
    lintegral_map h3 (measurable_fst.prodMk (measurable_read measurable_id _))]
  erw [lintegral_prod _ h4.aemeasurable]
  refine lintegral_congr fun z => ?_
  have := probability_post μ measurable_id hσ z
  have h5 : Measurable (fun u : E × E => F (u.1, append σ z u.2)) := by
    unfold append
    fun_prop
  exact lintegral_lintegral_swap h5.aemeasurable

theorem map_original (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) :
    (law μ b σ).map (fun u => (replica u.1 none, u.2)) = original μ σ := by
  have hm : Measurable (fun u : Sample κ ι => (replica u.1 none, u.2)) :=
    ((measurable_replica _).comp measurable_fst).prodMk measurable_snd
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF hm, lintegral_law b hσ
    (F := fun u => F (replica u.1 none, u.2)) (hF.comp hm), lintegral_original μ hσ hF]
  refine lintegral_congr fun A => ?_
  have he := conditional_map_replica μ b hσ A none
  rw [reading_none, scale_none] at he
  rw [← he, lintegral_map (f := fun x => F (x, A))
    (hF.comp measurable_prodMk_right) (measurable_replica none)]

theorem map_original_reading (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) (a : Option κ) :
    (law μ b σ).map (fun u => (replica u.1 none, reading b u.2 a)) =
      direct μ (scale b σ a) := by
  have hm : Measurable (fun u : Sample κ ι => (replica u.1 none, u.2)) :=
    ((measurable_replica _).comp measurable_fst).prodMk measurable_snd
  have hr : Measurable (fun u : E × Signal ι => (u.1, reading b u.2 a)) :=
    measurable_fst.prodMk ((continuous_reading b a).measurable.comp measurable_snd)
  rw [← original_reading μ b σ a, ← map_original μ b hσ, Measure.map_map hr hm]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica
end
