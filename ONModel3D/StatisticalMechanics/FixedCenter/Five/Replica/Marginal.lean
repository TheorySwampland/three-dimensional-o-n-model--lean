module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Posterior
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Fubini

/-! Every replica and its own reading have the joint law of the original direct
Gaussian experiment at that scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica

open MeasureTheory ProbabilityTheory Set Heat
open Linear (replica)
open scoped ENNReal

variable {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "E" => (ι → ℝ)
variable {σ : ℝ} {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]

omit [Fintype κ] in
theorem measurable_pair (b : κ → Bool) (a : Option κ) :
    Measurable (fun u : Sample κ ι => (replica u.1 a, reading b u.2 a)) :=
  ((measurable_replica _).comp measurable_fst).prodMk
    ((continuous_reading _ _).measurable.comp measurable_snd)

theorem map_pair_direct (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) (a : Option κ) :
    (law μ b σ).map (fun u => (replica u.1 a, reading b u.2 a)) = direct μ (scale b σ a) := by
  have hm := measurable_pair (ι := ι) b a
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hZ := (continuous_reading (ι := ι) b a).measurable
  have hf := measurable_lintegral_post μ (scale b σ a) measurable_id hF
  rw [lintegral_map hF hm, lintegral_law b hσ
    (F := fun u => F (replica u.1 a, reading b u.2 a)) (hF.comp hm),
    lintegral_direct μ (scale_pos b hσ a) hF, ← signal_map_reading μ b hσ a]
  erw [lintegral_map hf hZ]
  refine lintegral_congr fun A => ?_
  dsimp only [id_eq]
  rw [← conditional_map_replica μ b hσ A a, lintegral_map
    (f := fun x => F (x, reading b A a)) (hF.comp measurable_prodMk_right)
    (measurable_replica a)]

theorem map_replica_reading (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) (a : Option κ) :
    (law μ b σ).map (fun u => (replica u.1 a, reading b u.2 a)) =
      (μ.prod (noise ι)).map (fun x => (x.1, read id (scale b σ a) x)) :=
  map_pair_direct μ b hσ a

theorem map_replica (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) (a : Option κ) :
    (law μ b σ).map (fun u => replica u.1 a) = μ := by
  have h := congrArg (Measure.map Prod.fst) (map_pair_direct μ b hσ a)
  rw [Measure.map_map measurable_fst (measurable_pair b a), direct_fst] at h
  exact h

theorem map_reading (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) (a : Option κ) :
    (law μ b σ).map (fun u => reading b u.2 a) = observed μ id (scale b σ a) := by
  have h := congrArg (Measure.map Prod.snd) (map_pair_direct μ b hσ a)
  rw [Measure.map_map measurable_snd (measurable_pair b a), direct_snd] at h
  exact h

theorem integral_replica (b : κ → Bool) (hσ : 0 < σ) (a : Option κ)
    {f : E → ℝ} (hf : AEStronglyMeasurable f μ) :
    (∫ u, f (replica u.1 a) ∂law μ b σ) = ∫ x, f x ∂μ := by
  have hm : Measurable (fun u : Sample κ ι => replica u.1 a) :=
    (measurable_replica _).comp measurable_fst
  exact ((integral_map hm.aemeasurable (μ := law μ b σ) (f := f)
    (by rw [map_replica μ b hσ a]; exact hf)).symm).trans
      (by rw [map_replica μ b hσ a])

theorem integrable_replica (b : κ → Bool) (hσ : 0 < σ) (a : Option κ)
    {f : E → ℝ} (hf : Integrable f μ) :
    Integrable (fun u => f (replica u.1 a)) (law μ b σ) := by
  have hm : Measurable (fun u : Sample κ ι => replica u.1 a) :=
    (measurable_replica _).comp measurable_fst
  exact Integrable.comp_measurable (g := f) (by rw [map_replica μ b hσ a]; exact hf) hm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica
end
