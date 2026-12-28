module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.State
public import ONModel3D.StatisticalMechanics.GibbsLimit

/-! # Resampling the complete interior at fixed exterior

The DLR kernel leaves the old wall unchanged. Under the updated prior
the conditional contribution is therefore just a posterior draw from
that same prior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open Gap.Report (Test)

variable {I : Type} [Fintype I] {r : ℕ} {ν : Grid.Law}
    {S : I × Fin 2 → Observable} {f : State I r → SpinConfiguration 2 → ℝ}

theorem wall_stable (r : ℕ) (σ : SpinConfiguration 2) :
    ∀ᵐ τ ∂(prior r σ).toMeasure, read (cubeWall r) τ = read (cubeWall r) σ := by
  let H := fillRegion (box (r-1)) σ
  have hc : Continuous H := continuous_fill _ _
  have hp : ∀ᵐ τ ∂(prior r σ).toMeasure, τ ∈ Set.range H := by
    rw [prior,updateLaw,volumeLaw,ProbabilityMeasure.toMeasure_map]
    exact ae_map_mem_range (isCompact_range hc).measurableSet hc.measurable.aemeasurable
  filter_upwards [hp] with τ hτ
  obtain ⟨η,rfl⟩ := hτ
  funext i
  have hi : i.val ∉ box (r-1) := (Finset.mem_sdiff.mp i.property).2
  change fillRegion (box (r-1)) σ η i.val = σ i.val
  rw [fillRegion,dite_eq_right hi]

theorem stable_data (r : ℕ) (σ : SpinConfiguration 2) (J : Type) [Fintype J] :
    ∀ᵐ p : Source J ∂(prior r σ).toMeasure.prod (Grid.noise J),
      prior r p.1 = prior r σ ∧ read (cubeWall r) p.1 = read (cubeWall r) σ :=
  (Measure.quasiMeasurePreserving_fst (ν := Grid.noise J)).ae
    ((update_stable_ae (box (r-1)) σ).and (wall_stable r σ))

theorem conditional_fiber (hS : ∀ u, Measurable (S u)) (hf : Test (Function.uncurry f) 1)
    (σ : SpinConfiguration 2) :
    (∫ p, conditional r S f p ∂(prior r σ).toMeasure.prod (Grid.noise I)) =
      ∫ p, f (state r S p) p.1 ∂(prior r σ).toMeasure.prod (Grid.noise I) := by
  let g (y : Noise I) := f (y,read (cubeWall r) σ)
  have hg : Test (Function.uncurry g) 1 :=
    hf.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  refine Eq.trans ?_ ((average (prior r σ) hS hg).symm.trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [stable_data r σ I] with p hp
    simp only [conditional,state,hp.1,hp.2,g]
  · refine integral_congr_ae ?_
    filter_upwards [stable_data r σ I] with p hp
    simp only [g,state,hp.2]

theorem disintegrate (hν : IsFreeBoundaryState betaChi ν)
    (r : ℕ) {g : Source I → ℝ} (hg : Test g 1) :
    (∫ p, g p ∂ν.toMeasure.prod (Grid.noise I)) =
      ∫ σ, ∫ p, g p ∂(prior r σ).toMeasure.prod (Grid.noise I) ∂ν.toMeasure := by
  let κ := specification 2 betaChi (box (r-1)) ×ₖ
    Kernel.const (SpinConfiguration 2) (Grid.noise I)
  have he : κ ∘ₘ ν.toMeasure = ν.toMeasure.prod (Grid.noise I) :=
    preserved_prod ((gibbs_iff_specification betaChi ν).mp (free_isGibbs hν) _)
  have hi := hg.integrable (κ ∘ₘ ν.toMeasure)
  rw [← he,Measure.comp_eq_comp_const_apply]
  rw [Measure.comp_eq_comp_const_apply] at hi
  rw [Kernel.integral_comp hi,Kernel.const_apply]
  simp only [κ,Kernel.prod_apply,Kernel.const_apply]
  rfl

theorem conditional_identity (hν : IsFreeBoundaryState betaChi ν)
    (hS : ∀ u, Measurable (S u)) (hf : Test (Function.uncurry f) 1) :
    (∫ p, conditional r S f p ∂ν.toMeasure.prod (Grid.noise I)) =
      ∫ p, f (state r S p) p.1 ∂ν.toMeasure.prod (Grid.noise I) := by
  have ht : Test (fun p => f (state r S p) p.1) 1 :=
    hf.comp ((measurable_state r hS).prodMk measurable_fst)
  rw [disintegrate hν r (conditional_test hS hf),disintegrate hν r ht]
  exact integral_congr_ae (.of_forall (conditional_fiber hS hf))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation
end
