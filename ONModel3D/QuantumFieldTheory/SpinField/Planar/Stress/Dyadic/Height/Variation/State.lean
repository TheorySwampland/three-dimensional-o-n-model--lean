module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Boundary

/-! # The two averages at a finite exterior wall

The true data include the noisy table and the spin pattern on the wall.
Conditioning the prior on the exterior changes the posterior of the
local record without changing the observed data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open Gap.Report (Test)

variable {I : Type} [Fintype I] {r : ℕ}
    {S : I × Fin 2 → Observable} {f : State I r → SpinConfiguration 2 → ℝ}

def state (r : ℕ) (S : I × Fin 2 → Observable) (p : Source I) : State I r :=
  (output S p,read (cubeWall r) p.1)

omit [Fintype I] in
theorem measurable_state (r : ℕ) (hS : ∀ u, Measurable (S u)) : Measurable (state r S) :=
  (measurable_output hS).prodMk ((continuous_read _).measurable.comp measurable_fst)

def conditional (r : ℕ) (S : I × Fin 2 → Observable)
    (f : State I r → SpinConfiguration 2 → ℝ) (p : Source I) : ℝ :=
  ∫ τ, f (state r S p) τ ∂post (prior r p.1) S (output S p)

def unconditional (r : ℕ) (ν : Grid.Law) (S : I × Fin 2 → Observable)
    (f : State I r → SpinConfiguration 2 → ℝ) (p : Source I) : ℝ :=
  ∫ τ, f (state r S p) τ ∂post ν S (output S p)

theorem conditional_test (hS : ∀ u, Measurable (S u)) (hf : Test (Function.uncurry f) 1) :
    Test (conditional r S f) 1 := by
  have ht := hf.comp ((measurable_state r hS).prodMap (measurable_id (α := SpinConfiguration 2)))
  have hm := (ht.1.stronglyMeasurable.integral_kernel_prod_right'
    (κ := Endpoint.wall r hS)).measurable
  exact ⟨hm,fun p => (by_section hf (state r S p)).mean (Endpoint.wall r hS p)⟩

def pairTest (f : State I r → SpinConfiguration 2 → ℝ) (y : Noise I)
    (σ τ : SpinConfiguration 2) : ℝ :=
  f (y,read (cubeWall r) τ) σ

omit [Fintype I] in
theorem pair_test (hf : Test (Function.uncurry f) 1) (y : Noise I) :
    Test (Function.uncurry (pairTest f y)) 1 :=
  hf.comp ((measurable_const.prodMk ((continuous_read _).measurable.comp
    measurable_snd)).prodMk measurable_fst)

def expect (ν : Grid.Law) (S : I × Fin 2 → Observable)
    (f : State I r → SpinConfiguration 2 → ℝ) (y : Noise I) (τ : SpinConfiguration 2) : ℝ :=
  ∫ σ, pairTest f y σ τ ∂post ν S y

theorem expect_test (ν : Grid.Law) (hS : ∀ u, Measurable (S u))
    (hf : Test (Function.uncurry f) 1) :
    Test (Function.uncurry (expect ν S f)) 1 := by
  have ht : Test (fun p : (Noise I × SpinConfiguration 2) × SpinConfiguration 2 =>
      pairTest f p.1.1 p.2 p.1.2) 1 :=
    hf.comp ((measurable_fst.fst.prodMk
      ((continuous_read _).measurable.comp measurable_fst.snd)).prodMk measurable_snd)
  exact integrate_post ν hS measurable_fst
    (g := fun p σ => pairTest f p.1 σ p.2) ht

theorem unconditional_test (ν : Grid.Law) (hS : ∀ u, Measurable (S u))
    (hf : Test (Function.uncurry f) 1) :
    Test (unconditional r ν S f) 1 := by
  have ht := hf.comp ((measurable_state r hS).prodMap (measurable_id (α := SpinConfiguration 2)))
  have hm := (ht.1.stronglyMeasurable.integral_kernel_prod_right'
    (κ := Endpoint.base ν hS)).measurable
  exact ⟨hm,fun p => (by_section hf (state r S p)).mean (Endpoint.base ν hS p)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation
end
