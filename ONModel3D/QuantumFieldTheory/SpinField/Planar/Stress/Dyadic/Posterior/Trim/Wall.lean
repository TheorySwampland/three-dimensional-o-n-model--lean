module

import ONModel3D.StatisticalMechanics.GibbsLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Mixture

/-! Clipping at a fixed Gibbs boundary and then averaging the boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open Critical NonGaussian MeasureTheory Mesh.Grid
open QFTInfra.Foundation ProbabilityTheory


open StatisticalMechanics
open Filter
open scoped ProbabilityTheory

variable {I : Type} [Fintype I] {Λ : Finset Site} {ν : Law}
    {S : I × Fin 2 → Observable} {V : I → Axis → Fin 2 → Observable}
    {i : I} {b : Axis}

local notation "Noise" => (I × Fin 2 → ℝ)
local notation "Sample" => (SpinConfiguration 2 × Noise)

/-- Retain the true noisy observation when the prior is changed to
the conditional law given the external configuration. -/
def wallSample (Λ : Finset Site) (S : I × Fin 2 → Observable)
    (V : I → Axis → Fin 2 → Observable) (i : I) (b : Axis) (p : Sample) : ℝ :=
  sampledScore (updateLaw betaChi Λ p.1) S V i b p

def wallLaw (Λ : Finset Site) (S : I × Fin 2 → Observable)
    (V : I → Axis → Fin 2 → Observable) (i : I) (b : Axis) (p : Sample) : Measure ℝ :=
  scoreLaw (updateLaw betaChi Λ p.1) S V i b p

theorem wallLaw_measurable (Λ : Finset Site) (hS : ∀ u, Measurable (S u))
    (hV : ∀ i b j, Measurable (V i b j)) (i : I) (b : Axis) :
    Measurable (wallLaw Λ S V i b) := by
  let κ : Kernel Sample (SpinConfiguration 2) :=
    (specification 2 betaChi Λ).comap Prod.fst measurable_fst
  have hκ (p : Sample) : κ p = (updateLaw betaChi Λ p.1).toMeasure := rfl
  have hh := measurable_scoreLaw (P := fun p : Sample => updateLaw betaChi Λ p.1)
    κ hκ hS hV i b (q := id) measurable_id
  exact hh

theorem wallSample_measurable (Λ : Finset Site) (hS : ∀ u, Measurable (S u))
    (hV : ∀ i b j, Measurable (V i b j)) (i : I) (b : Axis) :
    Measurable (wallSample Λ S V i b) := by
  let κ : Kernel Sample ℝ := ⟨wallLaw Λ S V i b, wallLaw_measurable Λ hS hV i b⟩
  have hκ : IsMarkovKernel κ :=
    ⟨fun p => scoreLaw_probability (updateLaw betaChi Λ p.1) hS hV i b p⟩
  have hm := (measurable_id (α := ℝ)).stronglyMeasurable.integral_kernel (κ := κ)
  have he : wallSample Λ S V i b = fun p => ∫ t, id t ∂κ p := by
    funext p
    change sampledScore (updateLaw betaChi Λ p.1) S V i b p =
      ∫ t, id t ∂scoreLaw (updateLaw betaChi Λ p.1) S V i b p
    dsimp only [sampledScore, scoreLaw, image]
    rw [integral_map (measurable_score hS hV _ _ _).aemeasurable
      measurable_id.aestronglyMeasurable, posterior_eq_integral _ hS]
    rfl
  rw [he]
  exact hm.measurable

private theorem wall_control_at (Λ : Finset Site)
    (hS : ∀ u, IsBoundedObservable (S u)) (hV : ∀ k a j, IsBoundedObservable (V k a j))
    (i : I) (b : Axis) (σ : SpinConfiguration 2) :
    let μ := updateLaw betaChi Λ σ
    ClipControl (μ.toMeasure.prod (noise I)) (wallSample Λ S V i b)
      (wallLaw Λ S V i b) (speedSq μ V i b) := by
  intro μ
  have hm := fun u => (hS u).1
  have hn := fun k a j => (hV k a j).1
  have he : ∀ᵐ p : Sample ∂μ.toMeasure.prod (noise I), updateLaw betaChi Λ p.1 = μ :=
    (Measure.quasiMeasurePreserving_fst (ν := noise I)).ae (update_stable_ae Λ σ)
  refine (bounded_score_control μ hS hV i b).congr
    (wallSample_measurable Λ hm hn i b) (wallLaw_measurable Λ hm hn i b)
    (fun p => scoreLaw_probability (updateLaw betaChi Λ p.1) hm hn i b p) ?_ ?_
  · filter_upwards [he] with p hp
    rw [wallSample, hp]
  · filter_upwards [he] with p hp
    rw [wallLaw, hp]

omit [Fintype I] in
private theorem speedSq_average (hν : IsFreeBoundaryState betaChi ν) (Λ : Finset Site)
    (hV : ∀ k a j, IsBoundedObservable (V k a j)) (i : I) (b : Axis) :
    Integrable (fun σ => speedSq (updateLaw betaChi Λ σ) V i b) ν.toMeasure ∧
    (∫ σ, speedSq (updateLaw betaChi Λ σ) V i b ∂ν.toMeasure) = speedSq ν V i b := by
  have ht := (gibbs_iff_specification betaChi ν).mp (free_isGibbs hν) Λ
  have hi (j) : Integrable (fun σ => V i b j σ ^ 2)
      (specification 2 betaChi Λ ∘ₘ ν.toMeasure) := by
    rw [ht]
    simpa only [sq] using ((hV i b j).mul (hV i b j)).integrable ν
  have hi' (j) : Integrable
      (fun σ => ∫ τ, V i b j τ ^ 2 ∂(updateLaw betaChi Λ σ).toMeasure) ν.toMeasure := by
    have hj := hi j
    rw [Measure.comp_eq_comp_const_apply] at hj
    exact hj.integral_comp
  refine ⟨integrable_finsetSum _ fun j _ => hi' j, ?_⟩
  unfold speedSq
  rw [integral_finsetSum _ fun j _ => hi' j]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he := integral_specification betaChi Λ ν (hi j)
  rw [ht] at he
  exact he.symm

theorem wall_control (hν : IsFreeBoundaryState betaChi ν) (Λ : Finset Site)
    (hS : ∀ u, IsBoundedObservable (S u)) (hV : ∀ k a j, IsBoundedObservable (V k a j))
    (i : I) (b : Axis) :
    ClipControl (ν.toMeasure.prod (noise I)) (wallSample Λ S V i b)
      (wallLaw Λ S V i b) (speedSq ν V i b) := by
  have ht := (gibbs_iff_specification betaChi ν).mp (free_isGibbs hν) Λ
  obtain ⟨hi, he⟩ := speedSq_average hν Λ hV i b
  rw [← preserved_prod (μ := noise I) ht, ← he]
  refine ClipControl.compose _ hi fun σ => ?_
  rw [Kernel.prod_apply, Kernel.const_apply]
  exact wall_control_at Λ hS hV i b σ

theorem wallScore_integrable (hν : IsFreeBoundaryState betaChi ν) (Λ : Finset Site)
    (hS : ∀ u, IsBoundedObservable (S u)) (hV : ∀ k a j, IsBoundedObservable (V k a j))
    (i : I) (b : Axis) :
    Integrable (wallScore Λ S V i b) ν.toMeasure :=
  (wall_control hν Λ hS hV i b).integrable.integral_prod_left

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
