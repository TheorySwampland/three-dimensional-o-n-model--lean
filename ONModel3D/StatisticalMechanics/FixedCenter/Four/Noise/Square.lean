module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Mixture

/-! Integrability of the quadratic observable of a noisy record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise

open MeasureTheory ProbabilityTheory Finset
open Divergence (observable)

variable {T Ω : Type} [Fintype T] [DecidableEq T] [MeasurableSpace Ω]

open Five.Heat (noise)
variable {Y : Ω → T → ℝ}

omit [DecidableEq T] in
theorem continuous_obs : Continuous (observable (ι := T)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).pow _

omit [Fintype T] [DecidableEq T] in
theorem continuous_signal (S : Finset T) : Continuous (signal S) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).pow _

omit [Fintype T] [DecidableEq T] in
theorem memLp_read (S : Finset T) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hY : ∀ i : S, MemLp (fun ω => Y ω i) 4 ν) :
    MemLp (observable ∘ Five.Heat.read (read S ∘ Y) 1) 2 (ν.prod (noise S)) := by
  have h (i : S) : MemLp (fun z : Ω × (S → ℝ) => Y z.1 i + z.2 i) 4 (ν.prod (noise S)) := by
    have hu := (hY i).comp_measurePreserving (measurePreserving_fst (ν := noise S))
    have hv := (memLp_id_gaussianReal' 4 (by norm_num)).comp_measurePreserving
      ((measurePreserving_eval (fun _ : S => gaussianReal 0 1) i).comp
        (measurePreserving_snd (μ := ν)))
    exact hu.add hv
  have hf := memLp_finsetSum univ (f := fun (i : S) (z : Ω × (S → ℝ)) => (Y z.1 i + z.2 i)^2)
    fun i _ => memLp_square (h i)
  simpa only [Function.comp_def, Five.Heat.read, one_smul, observable, Pi.add_apply, read] using hf

omit [Fintype T] [DecidableEq T] in
theorem memLp_obs_of_memLp (S : Finset T) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hY : Measurable Y) (h : ∀ i : S, MemLp (fun ω => Y ω i) 4 ν) :
    MemLp observable 2 (law S ν Y) := by
  have hm := preserving S ν hY
  rw [← hm.map_eq, memLp_map_measure_iff continuous_obs.aestronglyMeasurable
    hm.measurable.aemeasurable]
  exact memLp_read S ν h

omit [Fintype T] [DecidableEq T] in
theorem integrable_inner (S : Finset T) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hY : Measurable Y) {f : (S → ℝ) → ℝ} (hf : Measurable f) (hi : Integrable f (law S ν Y)) :
    Integrable (fun ω => ∫ x, f x ∂channel S (Y ω)) ν := by
  have h := ((preserving S ν hY).integrable_comp_of_integrable hi).integral_prod_left
  exact h.congr (ae_of_all _ fun ω =>
    integral_preserving (preserving_shift S (Y ω)) hf.aestronglyMeasurable)

variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]

omit [DecidableEq T] in
theorem memLp_obs (S : Finset T) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hY : Continuous Y) : MemLp observable 2 (law S ν Y) :=
  memLp_obs_of_memLp S ν hY.measurable fun i =>
    ((continuous_apply i.val).comp hY).memLp_of_hasCompactSupport (.of_compactSpace _)

omit [DecidableEq T] in
theorem integral_obs_law (S : Finset T) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hY : Continuous Y) :
    (∫ x, observable x ∂law S ν Y) = (∫ ω, signal S (Y ω) ∂ν) + S.card := by
  have := probability S ν hY
  have hi : Integrable (fun ω => signal S (Y ω)) ν :=
    ((continuous_signal S).comp hY).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_law S ν hY.measurable continuous_obs.measurable
    ((memLp_obs S ν hY).integrable (by norm_num))]
  simp only [channel_obs]
  rw [integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise
end
