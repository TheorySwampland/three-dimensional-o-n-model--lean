module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Information

/-! The log density formula agrees with relative entropy of the joint output law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision

open InformationTheory
open scoped ENNReal

def blocks (I J : Type) : (I ⊕ J → ℝ) ≃ᵐ ((I → ℝ) × (J → ℝ)) :=
  MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J => ℝ)

theorem blocks_apply {I J : Type} (y : I ⊕ J → ℝ) :
    blocks I J y = (y ∘ Sum.inl, y ∘ Sum.inr) := rfl

variable {Ω I J : Type} [MeasurableSpace Ω] [Fintype I] [Fintype J]

theorem noise_blocks (I J : Type) [Fintype I] [Fintype J] :
    MeasurePreserving (blocks I J) (Heat.noise (I ⊕ J)) ((Heat.noise I).prod (Heat.noise J)) :=
  measurePreserving_sumPiEquivProdPi (fun _ => gaussianReal 0 1)

theorem blocks_density (μ : ProbabilityMeasure Ω) {S : I ⊕ J → Ω → ℝ}
    (hs : ∀ u, Measurable (S u)) :
    (Heat.observed μ.toMeasure (signal S) 1).map (blocks I J) =
      volume.withDensity (fun z =>
        ENNReal.ofReal (Heat.density μ.toMeasure (signal S) 1 ((blocks I J).symm z))) := by
  rw [Heat.observed_density μ.toMeasure (measurable_signal hs) one_pos]
  have he : MeasurePreserving (blocks I J) volume volume :=
    volume_measurePreserving_sumPiEquivProdPi (fun _ : I ⊕ J => ℝ)
  exact map_density he
    (Heat.continuous_density μ.toMeasure (measurable_signal hs) 1).measurable.ennreal_ofReal

theorem product_density (μ : ProbabilityMeasure Ω) {A : I → Ω → ℝ} {B : J → Ω → ℝ}
    (ha : ∀ i, Measurable (A i)) (hb : ∀ j, Measurable (B j)) :
    (Heat.observed μ.toMeasure (signal A) 1).prod (Heat.observed μ.toMeasure (signal B) 1) =
      volume.withDensity (fun z => ENNReal.ofReal
        (Heat.density μ.toMeasure (signal A) 1 z.1 * Heat.density μ.toMeasure (signal B) 1 z.2)) := by
  have hf := (Heat.continuous_density μ.toMeasure (measurable_signal ha) 1).measurable
  have hg := (Heat.continuous_density μ.toMeasure (measurable_signal hb) 1).measurable
  rw [Heat.observed_density μ.toMeasure (measurable_signal ha) one_pos,
    Heat.observed_density μ.toMeasure (measurable_signal hb) one_pos,
    prod_withDensity hf.ennreal_ofReal hg.ennreal_ofReal]
  apply congrArg (Measure.withDensity _)
  funext z
  exact (ENNReal.ofReal_mul
    (Heat.density_pos μ.toMeasure (measurable_signal ha) one_pos z.1).le).symm

variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
    {A : I → Ω → ℝ} {B : J → Ω → ℝ}

/-- The output pair is compared with the product of the two Gaussian
mixtures under the same prior. -/
theorem klDiv_eq (μ : ProbabilityMeasure Ω) (hA : ∀ i, Continuous (A i))
    (hB : ∀ j, Continuous (B j)) (h k : ℝ) :
    klDiv ((Heat.observed μ.toMeasure (signal (two A B h k)) 1).map
      (fun y => (y ∘ Sum.inl, y ∘ Sum.inr)))
      ((Heat.observed μ.toMeasure (signal (scale A h)) 1).prod
        (Heat.observed μ.toMeasure (signal (scale B k)) 1)) =
      ENNReal.ofReal (information μ A B h k) := by
  let e := blocks I J
  let S := two A B h k
  let L := scale A h
  let R := scale B k
  let H := Heat.observed μ.toMeasure (signal S) 1
  let P := H.map e
  let Q := (Heat.observed μ.toMeasure (signal L) 1).prod (Heat.observed μ.toMeasure (signal R) 1)
  let f := fun z => Heat.density μ.toMeasure (signal S) 1 (e.symm z)
  let g := fun z : (I → ℝ) × (J → ℝ) =>
    Heat.density μ.toMeasure (signal L) 1 z.1 * Heat.density μ.toMeasure (signal R) 1 z.2
  have hs (u) : Measurable (S u) := (continuous_two hA hB h k u).measurable
  have ha (i) : Measurable (L i) := (continuous_scale hA h i).measurable
  have hb (j) : Measurable (R j) := (continuous_scale hB k j).measurable
  have hf : Measurable f := (Heat.continuous_density μ.toMeasure
    (measurable_signal hs) 1).measurable.comp e.symm.measurable
  have hg : Measurable g :=
    ((Heat.continuous_density μ.toMeasure (measurable_signal ha) 1).measurable.comp
      measurable_fst).mul ((Heat.continuous_density μ.toMeasure
        (measurable_signal hb) 1).measurable.comp measurable_snd)
  have h₁ : IsProbabilityMeasure H := Heat.probability_observed _ (measurable_signal hs) _
  have h₂ := Heat.probability_observed μ.toMeasure (measurable_signal ha) 1
  have h₃ := Heat.probability_observed μ.toMeasure (measurable_signal hb) 1
  have hp : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr h₁
  have hq : IsProbabilityMeasure Q := by unfold Q; infer_instance
  have hr : MeasurePreserving (report S) (μ.toMeasure.prod (Heat.noise (I ⊕ J))) H :=
    ⟨measurable_report hs, rfl⟩
  have hu : MeasurePreserving e H P := ⟨e.measurable, rfl⟩
  have he (p : Sample Ω (I ⊕ J)) :
      Real.log (f ((e ∘ report S) p) / g ((e ∘ report S) p)) =
        infoDensity μ A B h k (report S p) := by
    simp only [Function.comp_apply, f, e.symm_apply_apply]
    rfl
  have hi : Integrable (fun p => Real.log (f ((e ∘ report S) p) / g ((e ∘ report S) p)))
      (μ.toMeasure.prod (Heat.noise (I ⊕ J))) :=
    (integrable_infoDensity μ hA hB h k).congr (.of_forall fun p => (he p).symm)
  refine (klDiv_ratio (P := P) (Q := Q) hf hg
    (fun _ => Heat.density_pos _ (measurable_signal hs) one_pos _)
    (fun _ => mul_pos (Heat.density_pos _ (measurable_signal ha) one_pos _)
      (Heat.density_pos _ (measurable_signal hb) one_pos _)) (blocks_density μ hs)
      (product_density μ ha hb) (hu.comp hr) hi).trans ?_
  exact congrArg ENNReal.ofReal (integral_congr_ae (.of_forall he))

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
