module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Trim

/-! # Filling the missing noise coordinates

An embedding of report labels keeps both noise coordinates of each
surviving sensor. All remaining coordinates are supplied by a fresh
copy of the larger noise array. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open Root
open scoped Classical

abbrev Noise (I : Type) := I × Fin 2 → ℝ

variable {I J : Type}

def combine (e : J ↪ I) (u : Noise J) (v : Noise I) : Noise I :=
  fun p => if h : p.1 ∈ Set.range e then u (h.choose,p.2) else v p

theorem combine_kept (e : J ↪ I) (u : Noise J) (v : Noise I) (j : J) (c : Fin 2) :
    combine e u v (e j,c) = u (j,c) := by
  have h : e j ∈ Set.range e := ⟨j,rfl⟩
  change (if h : e j ∈ Set.range e then u (h.choose,c) else _) = _
  rw [dite_eq_left h,e.injective h.choose_spec]

theorem combine_other (e : J ↪ I) (u : Noise J) (v : Noise I) (i : I) (c : Fin 2)
    (h : i ∉ Set.range e) : combine e u v (i,c) = v (i,c) :=
  dite_eq_right h

theorem measurable_combine (e : J ↪ I) : Measurable (Function.uncurry (combine e)) := by
  apply Measurable.of_eval
  rintro ⟨i,c⟩
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    simp only [Function.uncurry,combine_kept]
    exact (measurable_pi_apply _).comp measurable_fst
  simp only [Function.uncurry,combine_other _ _ _ _ _ hi]
  exact (measurable_pi_apply _).comp measurable_snd

private theorem preimage_combine (e : J ↪ I) (s : I × Fin 2 → Set ℝ) :
    (fun p : Noise I × Noise I => combine e (Trim.noise e p.1) p.2) ⁻¹'
        Set.pi Set.univ s =
      (Set.pi Set.univ (fun i => if i.1 ∈ Set.range e then s i else Set.univ)) ×ˢ
        (Set.pi Set.univ (fun i => if i.1 ∈ Set.range e then Set.univ else s i)) := by
  ext p
  rw [Set.mem_preimage,Set.mem_prod,Set.mem_pi,Set.mem_pi,Set.mem_pi]
  constructor
  · intro hp
    constructor
    · rintro ⟨i,c⟩ _
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hi
        simp only [ite_eq_left (show e j ∈ Set.range e from ⟨j,rfl⟩)]
        simpa only [combine_kept,Trim.noise] using hp (e j,c) (Set.mem_univ _)
      · simp only [ite_eq_right hi]
        exact Set.mem_univ _
    · rintro ⟨i,c⟩ _
      by_cases hi : i ∈ Set.range e
      · simp only [ite_eq_left hi]
        exact Set.mem_univ _
      simp only [ite_eq_right hi]
      simpa only [combine_other _ _ _ _ _ hi] using hp (i,c) (Set.mem_univ _)
  · rintro ⟨h₁,h₂⟩ ⟨i,c⟩ _
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      rw [combine_kept]
      have h := h₁ (e j,c) (Set.mem_univ _)
      simpa only [ite_eq_left (show e j ∈ Set.range e from ⟨j,rfl⟩),Trim.noise] using h
    rw [combine_other _ _ _ _ _ hi]
    simpa only [ite_eq_right hi] using h₂ (i,c) (Set.mem_univ _)

variable [Fintype I] [Fintype J]

theorem preserving_combine (e : J ↪ I) :
    MeasurePreserving (Function.uncurry (combine e))
      ((Grid.noise J).prod (Grid.noise I)) (Grid.noise I) := by
  have h := (Trim.preserving_noise e).prod (MeasurePreserving.id (Grid.noise I))
  have hm : Measurable fun p : Noise I × Noise I => combine e (Trim.noise e p.1) p.2 :=
    (measurable_combine e).comp h.measurable
  refine ⟨measurable_combine e,?_⟩
  rw [← h.map_eq,Measure.map_map (measurable_combine e) h.measurable]
  change (Measure.map (fun p : Noise I × Noise I => combine e (Trim.noise e p.1) p.2)
    ((Grid.noise I).prod (Grid.noise I))) = _
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hm (.pi Set.countable_univ (fun i _ => hs i)),preimage_combine,
    Measure.prod_prod,Grid.noise,Measure.pi_pi,Measure.pi_pi,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i.1 ∈ Set.range e <;> simp [hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation
end
