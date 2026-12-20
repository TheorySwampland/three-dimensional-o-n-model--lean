module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyInterior

/-! The internal part of either finite graph has exactly the free
partition function of the smaller volume. The same identification holds
with a charge supported in the smaller volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

open MeasureTheory

variable {Λ Ω : Finset Site}

theorem freePartition_eq_integral (β : ℝ) (Λ : Finset Site) :
    freePartition β Λ = ∫ η, QFTModel.ONModel3D.weight β Λ 0 η ∂reference 2 Λ := by
  rw [freePartition,partition,
    ← (points_preserving ↥Λ).integral_comp (points ↥Λ).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with η
  exact (free_weight β (Finset.Subset.refl Λ) η).symm

theorem angleWeight_internal (c : Colour) (β : ℝ) (h : Λ ⊆ Ω) (x : ↥Ω → Circle) :
    angleWeight (bondCharge Ω ∘ internalLift h) (interaction c β Ω ∘ internalLift h) 1 x =
      angleWeight (bondCharge Ω) (freeCoupling β Λ Ω) 1 x := by
  rw [interaction_internal,angleWeight,angleWeight]
  apply congrArg Real.exp
  refine Fintype.sum_of_injective (internalLift h) (internalLift h).injective _ _ ?_ ?_
  · intro e he
    have hx : ¬ (e.val.1 ∈ Λ ∧ target e.val ∈ Λ) :=
      fun he' => he ⟨⟨e.val,mem_internal.mpr he'⟩,rfl⟩
    rw [freeCoupling,ite_eq_right hx,zero_mul]
  · intro e
    have hx : freeCoupling β Λ Ω (internalLift h e) = β :=
      ite_eq_left (mem_internal.mp e.property)
    exact congrArg (fun a => a * re (bondCharge Ω (internalLift h e) x * 1)) hx.symm

theorem angleWeight_free_restrict (β : ℝ) (h : Λ ⊆ Ω) (x : ↥Ω → Circle) :
    angleWeight (bondCharge Ω) (freeCoupling β Λ Ω) 1 x =
      angleWeight (bondCharge Λ) (freeCoupling β Λ Λ) 1
        (Finset.restrict₂ (π := fun _ => Circle) h x) := by
  obtain ⟨η,rfl⟩ := (points ↥Ω).surjective x
  exact (free_weight β h η).symm.trans
    (free_weight β (Finset.Subset.refl Λ) (Finset.restrict₂ (π := fun _ => Spin 2) h η))

theorem coefficient_internal (c : Colour) (β : ℝ) (h : Λ ⊆ Ω) (p : Charge ↥Λ) :
    coefficient (bondCharge Ω ∘ internalLift h) (interaction c β Ω ∘ internalLift h)
        (extendCharge h p) = coefficient (bondCharge Λ) (freeCoupling β Λ Λ) p := by
  have he : product ↥Λ = (product ↥Ω).map (Finset.restrict₂ (π := fun _ => Circle) h) :=
    isProjectiveMeasureFamily_pi (fun _ : Site => uniform) Ω Λ h
  have hf : Continuous fun x => re (p x) *
      angleWeight (bondCharge Λ) (freeCoupling β Λ Λ) 1 x :=
    (continuous_re.comp (map_continuous p)).mul
      (continuous_angleWeight (bondCharge Λ) (freeCoupling β Λ Λ) 1)
  rw [coefficient,coefficient,he,integral_map
    (Finset.measurable_restrict₂ (X := fun _ => Circle) h).aemeasurable hf.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  rw [angleWeight_internal,angleWeight_free_restrict β h]
  rfl

theorem partition_internal (c : Colour) (β : ℝ) (h : Λ ⊆ Ω) :
    partition (bondCharge Ω ∘ internalLift h) (interaction c β Ω ∘ internalLift h) 1 =
      freePartition β Λ := by
  have he := coefficient_internal c β h 1
  have hp : extendCharge h 1 = 1 := by
    apply DFunLike.ext
    intro x
    rfl
  rw [hp,coefficient_one,coefficient_one] at he
  exact he

theorem fourier_internal (c : Colour) (β : ℝ) (h : Λ ⊆ Ω) (p : Charge ↥Λ) :
    fourier (bondCharge Ω ∘ internalLift h) (interaction c β Ω ∘ internalLift h)
        (extendCharge h p) = fourier (bondCharge Λ) (freeCoupling β Λ Λ) p := by
  rw [fourier,fourier,coefficient_internal,partition_internal,freePartition]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end
