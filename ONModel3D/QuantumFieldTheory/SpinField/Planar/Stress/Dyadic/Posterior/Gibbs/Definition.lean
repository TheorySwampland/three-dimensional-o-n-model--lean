module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Update
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Kernel

/-! Finite Gibbs updates at a prescribed noisy output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory ProbabilityTheory Filter StatisticalMechanics NonGaussian
open StatisticalMechanics.FixedCenter.Five
open scoped ProbabilityTheory

variable {I : Type} [Fintype I]
    (S : I × Fin 2 → Observable) (hS : ∀ u, Measurable (S u)) (y : I × Fin 2 → ℝ)

def conditioned (Λ : Finset Site) (σ : SpinConfiguration 2) :
    ProbabilityMeasure (SpinConfiguration 2) :=
  ⟨Heat.post (updateLaw betaChi Λ σ).toMeasure (table S) 1 y,
    Heat.probability_post _ (measurable_table hS) one_pos y⟩

theorem measurable_conditioned_measure (Λ : Finset Site) :
    Measurable fun σ => (conditioned S hS y Λ σ).toMeasure := by
  have hm := measurable_image (P := updateLaw (N := 2) betaChi Λ)
    (specification 2 betaChi Λ) (fun _ => rfl) hS (y := fun _ => y) measurable_const
    (F := fun _ => id) measurable_snd
  simp only [image, Measure.map_id] at hm
  exact hm

theorem measurable_conditioned (Λ : Finset Site) :
    Measurable (conditioned S hS y Λ) :=
  (measurable_conditioned_measure S hS y Λ).subtype_mk

def conditioned.kernel (Λ : Finset Site) :
    Kernel (SpinConfiguration 2) (SpinConfiguration 2) :=
  ⟨fun σ => (conditioned S hS y Λ σ).toMeasure, measurable_conditioned_measure S hS y Λ⟩

instance conditioned.markov (Λ : Finset Site) : IsMarkovKernel (conditioned.kernel S hS y Λ) :=
  ⟨fun σ => (conditioned S hS y Λ σ).property⟩

theorem conditioned.fixed (Λ : Finset Site) (σ : SpinConfiguration 2) :
    ∀ᵐ τ ∂(conditioned S hS y Λ σ).toMeasure, ∀ x ∉ Λ, τ x = σ x := by
  have ha : (conditioned S hS y Λ σ).toMeasure ≪ (updateLaw betaChi Λ σ).toMeasure :=
    withDensity_absolutelyContinuous _ _
  apply ha.ae_le
  rw [updateLaw, volumeLaw, ProbabilityMeasure.toMeasure_map]
  refine ae_all_iff.mpr fun x => ?_
  by_cases hx : x ∈ Λ
  · exact .of_forall fun _ h => (h hx).elim
  simp only [hx, not_false_eq_true, forall_const]
  refine (ae_map_iff (continuous_fill Λ σ).measurable.aemeasurable
    (measurableSet_eq_fun (measurable_pi_apply x) measurable_const)).mpr ?_
  exact .of_forall fun _ => by simp [fillRegion, hx]

theorem conditioned.integral (Λ : Finset Site) (σ : SpinConfiguration 2) (X : Observable) :
    (∫ τ, X τ ∂(conditioned S hS y Λ σ).toMeasure) =
      gibbsAverage Λ (fun τ => X τ * likelihood S y τ) σ / gibbsAverage Λ (likelihood S y) σ :=
  (posterior_eq_integral (updateLaw betaChi Λ σ) hS y X).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
