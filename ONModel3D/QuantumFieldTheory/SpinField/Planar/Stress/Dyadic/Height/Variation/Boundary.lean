module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Local

/-! # A boundary test using only visible wall data

The joint test attaining the conditional variation is indexed by the
noisy report and the finite wall. Neither a choice of exterior extension
nor an additional unobserved interior spin is part of the test data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open Gap.Report (Test)

variable {I E : Type} [Fintype I] [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] {r : ℕ}
    {S : I × Fin 2 → Observable} {F : SpinConfiguration 2 → E}

abbrev State (I : Type) (r : ℕ) := Noise I × Pattern 2 (cubeWall r)

def given (r : ℕ) (hS : ∀ u, Measurable (S u)) (hF : Measurable F) : Kernel (State I r) E := by
  let P (p : State I r) := prior r (copyWall r p.2)
  let κ : Kernel (State I r) (SpinConfiguration 2) :=
    (specification 2 betaChi (box (r-1))).comap
      (fun p => copyWall r p.2) ((measurable_copyWall r).comp measurable_snd)
  exact ⟨fun p => image (P p) S p.1 F,measurable_image κ (P := P) (fun _ => rfl)
    hS measurable_fst (F := fun _ => F) (hF.comp measurable_snd)⟩

omit [MeasurableSpace.CountablyGenerated E] in
theorem given_eq (hr : 0 < r) (hS : ∀ u, Measurable (S u))
    (hs : ∀ u, DependsOn (S u) (box r : Set Site)) (hF : Measurable F)
    (hf : DependsOn F (box r : Set Site)) (y : Noise I) (σ : SpinConfiguration 2) :
    given r hS hF (y,read (cubeWall r) σ) = image (prior r σ) S y F :=
  wall_copy_image hr hS hs hF hf y σ

theorem wall_witness (ν : Grid.Law) (hr : 0 < r) (hS : ∀ u, Measurable (S u))
    (hs : ∀ u, DependsOn (S u) (box r : Set Site)) (hF : Measurable F)
    (hf : DependsOn F (box r : Set Site)) {A : Finset Site}
    (ha : DependsOn F (A : Set Site)) :
    ∃ f : State I r → SpinConfiguration 2 → ℝ, Test (Function.uncurry f) 1 ∧
      (∀ p, DependsOn (f p) (A : Set Site)) ∧
      ∀ y σ, tvDist (image ν S y F) (image (prior r σ) S y F) =
        (∫ τ, f (y,read (cubeWall r) σ) τ ∂post (prior r σ) S y) -
          ∫ τ, f (y,read (cubeWall r) σ) τ ∂post ν S y := by
  let κ := given r hS hF
  let η : Kernel (State I r) E := ((lawAt ν hS).map F).comap Prod.fst measurable_fst
  have : IsMarkovKernel κ := ⟨fun p =>
    image_probability (prior r (copyWall r p.2)) hS p.1 hF⟩
  have : IsMarkovKernel ((lawAt ν hS).map F) := Kernel.IsMarkovKernel.map _ hF
  have : IsMarkovKernel η := by unfold η; infer_instance
  let g := sign κ η
  have hg : Test (Function.uncurry g) 1 := sign_test κ η
  refine ⟨fun p τ => g p (F τ),hg.comp (measurable_id.prodMap hF),?_,?_⟩
  · exact fun p _ _ h => congrArg (g p) (ha h)
  intro y σ
  let p : State I r := (y,read (cubeWall r) σ)
  have hm := (by_section hg p).1.stronglyMeasurable
  have hκ : κ p = image (prior r σ) S y F := given_eq hr hS hs hF hf y σ
  have hη : η p = image ν S y F := lawAt_map ν hS hF y
  have hh : tvDist (κ p) (η p) = (∫ x, g p x ∂κ p) - ∫ x, g p x ∂η p :=
    sign_eq κ η p
  rw [hκ,hη,image,image,integral_map_of_stronglyMeasurable hF hm,
    integral_map_of_stronglyMeasurable hF hm] at hh
  rw [tvDist_comm]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation
end
