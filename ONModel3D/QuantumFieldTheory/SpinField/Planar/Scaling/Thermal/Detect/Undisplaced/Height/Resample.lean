module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Height.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Test

/-! Resampling of the heights of one row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Height.Variation

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Height Stress.Fixed.Construction.Mesh.Height.Variation

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open Gap.Report (Test)

variable {I : Type} [Fintype I] {r : ℕ}
    {S : I × Fin 2 → Observable} {f : State I r → SpinConfiguration 2 → ℝ}

variable (β) in
def conditional (r : ℕ) (S : I × Fin 2 → Observable)
    (f : State I r → SpinConfiguration 2 → ℝ) (p : Source I) : ℝ :=
  ∫ τ, f (state r S p) τ ∂post (prior β r p.1) S (output S p)

theorem conditional_test (hS : ∀ u, Measurable (S u)) (hf : Gap.Report.Test (Function.uncurry f) 1) :
    Gap.Report.Test (conditional β r S f) 1 := by
  have ht := hf.comp ((measurable_state r hS).prodMap (measurable_id (α := SpinConfiguration 2)))
  have hm := (ht.1.stronglyMeasurable.integral_kernel_prod_right'
    (κ := Endpoint.wall β r hS)).measurable
  exact ⟨hm,fun p => (by_section hf (state r S p)).mean (Endpoint.wall β r hS p)⟩

end

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open Gap.Report (Test)

variable {I : Type} [Fintype I] {r : ℕ} {ν : Grid.Law}
    {S : I × Fin 2 → Observable} {f : State I r → SpinConfiguration 2 → ℝ}

theorem wall_stable (r : ℕ) (σ : SpinConfiguration 2) :
    ∀ᵐ τ ∂(prior β r σ).toMeasure, LayerBridge.Exterior.read (cubeWall r) τ = LayerBridge.Exterior.read (cubeWall r) σ := by
  let H := fillRegion (box (r-1)) σ
  have hc : Continuous H := continuous_fill _ _
  have hp : ∀ᵐ τ ∂(prior β r σ).toMeasure, τ ∈ Set.range H := by
    rw [prior,updateLaw,volumeLaw,ProbabilityMeasure.toMeasure_map]
    exact ae_map_mem_range (isCompact_range hc).measurableSet hc.measurable.aemeasurable
  filter_upwards [hp] with τ hτ
  obtain ⟨η,rfl⟩ := hτ
  funext i
  have hi : i.val ∉ box (r-1) := (Finset.mem_sdiff.mp i.property).2
  change fillRegion (box (r-1)) σ η i.val = σ i.val
  rw [fillRegion,dite_eq_right hi]

theorem stable_data (r : ℕ) (σ : SpinConfiguration 2) (J : Type) [Fintype J] :
    ∀ᵐ p : Source J ∂(prior β r σ).toMeasure.prod (Grid.noise J),
      prior β r p.1 = prior β r σ ∧ LayerBridge.Exterior.read (cubeWall r) p.1 = LayerBridge.Exterior.read (cubeWall r) σ :=
  (Measure.quasiMeasurePreserving_fst (ν := Grid.noise J)).ae
    ((Posterior.update_stable_ae (box (r-1)) σ).and (wall_stable r σ))

theorem conditional_fiber (hS : ∀ u, Measurable (S u)) (hf : Gap.Report.Test (Function.uncurry f) 1)
    (σ : SpinConfiguration 2) :
    (∫ p, conditional β r S f p ∂(prior β r σ).toMeasure.prod (Grid.noise I)) =
      ∫ p, f (state r S p) p.1 ∂(prior β r σ).toMeasure.prod (Grid.noise I) := by
  let g (y : Noise I) := f (y,LayerBridge.Exterior.read (cubeWall r) σ)
  have hg : Gap.Report.Test (Function.uncurry g) 1 :=
    hf.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  refine Eq.trans ?_ ((average (prior β r σ) hS hg).symm.trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [stable_data r σ I] with p hp
    simp only [conditional,state,hp.1,hp.2,g]
  · refine integral_congr_ae ?_
    filter_upwards [stable_data r σ I] with p hp
    simp only [g,state,hp.2]

theorem disintegrate (hν : Row β ν)
    (r : ℕ) {g : Source I → ℝ} (hg : Gap.Report.Test g 1) :
    (∫ p, g p ∂ν.toMeasure.prod (Grid.noise I)) =
      ∫ σ, ∫ p, g p ∂(prior β r σ).toMeasure.prod (Grid.noise I) ∂ν.toMeasure := by
  let κ := specification 2 β (box (r-1)) ×ₖ
    Kernel.const (SpinConfiguration 2) (Grid.noise I)
  have he : κ ∘ₘ ν.toMeasure = ν.toMeasure.prod (Grid.noise I) :=
    preserved_prod ((gibbs_iff_specification β ν).mp hν.gibbs _)
  have hi := hg.integrable (κ ∘ₘ ν.toMeasure)
  rw [← he,Measure.comp_eq_comp_const_apply]
  rw [Measure.comp_eq_comp_const_apply] at hi
  rw [Kernel.integral_comp hi,Kernel.const_apply]
  simp only [κ,Kernel.prod_apply,Kernel.const_apply]
  rfl

theorem conditional_identity (hν : Row β ν)
    (hS : ∀ u, Measurable (S u)) (hf : Gap.Report.Test (Function.uncurry f) 1) :
    (∫ p, conditional β r S f p ∂ν.toMeasure.prod (Grid.noise I)) =
      ∫ p, f (state r S p) p.1 ∂ν.toMeasure.prod (Grid.noise I) := by
  have ht : Gap.Report.Test (fun p => f (state r S p) p.1) 1 :=
    hf.comp ((measurable_state r hS).prodMk measurable_fst)
  rw [disintegrate hν r (conditional_test hS hf),disintegrate hν r ht]
  exact integral_congr_ae (.of_forall (conditional_fiber hS hf))

end

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open Gap.Report (Test)

variable {I E : Type} [Fintype I] [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] {r : ℕ}
    {S : I × Fin 2 → Observable} {F : SpinConfiguration 2 → E}

variable (β) in
def given (r : ℕ) (hS : ∀ u, Measurable (S u)) (hF : Measurable F) : Kernel (State I r) E := by
  let P (p : State I r) := prior β r (copyWall r p.2)
  let κ : Kernel (State I r) (SpinConfiguration 2) :=
    (specification 2 β (box (r-1))).comap
      (fun p => copyWall r p.2) ((measurable_copyWall r).comp measurable_snd)
  exact ⟨fun p => image (P p) S p.1 F,measurable_image κ (P := P) (fun _ => rfl)
    hS measurable_fst (F := fun _ => F) (hF.comp measurable_snd)⟩

omit [MeasurableSpace.CountablyGenerated E] in
theorem given_eq (hr : 0 < r) (hS : ∀ u, Measurable (S u))
    (hs : ∀ u, DependsOn (S u) (box r : Set Site)) (hF : Measurable F)
    (hf : DependsOn F (box r : Set Site)) (y : Noise I) (σ : SpinConfiguration 2) :
    given β r hS hF (y,LayerBridge.Exterior.read (cubeWall r) σ) = image (prior β r σ) S y F :=
  wall_copy_image hr hS hs hF hf y σ

theorem wall_witness (ν : Grid.Law) (hr : 0 < r) (hS : ∀ u, Measurable (S u))
    (hs : ∀ u, DependsOn (S u) (box r : Set Site)) (hF : Measurable F)
    (hf : DependsOn F (box r : Set Site)) {A : Finset Site}
    (ha : DependsOn F (A : Set Site)) :
    ∃ f : State I r → SpinConfiguration 2 → ℝ, Gap.Report.Test (Function.uncurry f) 1 ∧
      (∀ p, DependsOn (f p) (A : Set Site)) ∧
      ∀ y σ, tvDist (image ν S y F) (image (prior β r σ) S y F) =
        (∫ τ, f (y,LayerBridge.Exterior.read (cubeWall r) σ) τ ∂post (prior β r σ) S y) -
          ∫ τ, f (y,LayerBridge.Exterior.read (cubeWall r) σ) τ ∂post ν S y := by
  let κ := given β r hS hF
  let η : Kernel (State I r) E := ((lawAt ν hS).map F).comap Prod.fst measurable_fst
  have : IsMarkovKernel κ := ⟨fun p =>
    image_probability (prior β r (copyWall r p.2)) hS p.1 hF⟩
  have : IsMarkovKernel ((lawAt ν hS).map F) := Kernel.IsMarkovKernel.map _ hF
  have : IsMarkovKernel η := by unfold η; infer_instance
  let g := sign κ η
  have hg : Gap.Report.Test (Function.uncurry g) 1 := sign_test κ η
  refine ⟨fun p τ => g p (F τ),hg.comp (measurable_id.prodMap hF),?_,?_⟩
  · exact fun p _ _ h => congrArg (g p) (ha h)
  intro y σ
  let p : State I r := (y,LayerBridge.Exterior.read (cubeWall r) σ)
  have hm := (by_section hg p).1.stronglyMeasurable
  have hκ : κ p = image (prior β r σ) S y F := given_eq hr hS hs hF hf y σ
  have hη : η p = image ν S y F := lawAt_map ν hS hF y
  have hh : tvDist (κ p) (η p) = (∫ x, g p x ∂κ p) - ∫ x, g p x ∂η p :=
    sign_eq κ η p
  rw [hκ,hη,image,image,integral_map_of_stronglyMeasurable hF hm,
    integral_map_of_stronglyMeasurable hF hm] at hh
  rw [tvDist_comm]
  exact hh

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Height.Variation
end
