module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Algebra
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallGeometry
import ONModel3D.StatisticalMechanics.PhaseDiagram.Torus

/-! The update and the finite free cube both respect spatial cubic
changes of variables at the actual temperature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume

open Critical NonGaussian MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open OrderedPhase.Wall Stress.Fixed
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open Contact (project project_continuous)

local notation "Ω" => SpinConfiguration 2

private theorem update_expectation_comp (β : ℝ) {Λ : Finset Site} {θ : Site → Site}
    (hb : MapsBonds θ) (hi : Function.Bijective θ) (hs : Stable θ Λ) (X : Observable) (σ : Ω) :
    finiteExpectation β Λ (fun x => (σ x).val) (fun η => X (fillRegion Λ σ η ∘ θ)) =
      finiteExpectation β Λ (fun x => ((σ ∘ θ) x).val)
        (fun η => X (fillRegion Λ (σ ∘ θ) η)) := by
  have hw (η : Pattern 2 Λ) :
      ONModel3D.weight β Λ (fun x => ((σ ∘ θ) x).val) (η ∘ restrictSite hi hs) =
      ONModel3D.weight β Λ (fun x => (σ x).val) η := by
    rw [Pressure.weight_energy,Pressure.weight_energy,fillRegion_comp hi hs,incident_energy_comp hb hi hs]
  have hg (F : Pattern 2 Λ → ℝ) :
      (∫ η, F (η ∘ restrictSite hi hs) ∂reference 2 Λ) = ∫ η, F η ∂reference 2 Λ :=
    integral_spinProduct_reindex (restrictSite hi hs) F
  simp only [finiteExpectation]
  rw [← hg (fun η => X (fillRegion Λ (σ ∘ θ) η) *
      ONModel3D.weight β Λ (fun x => ((σ ∘ θ) x).val) η),
    ← hg (ONModel3D.weight β Λ (fun x => ((σ ∘ θ) x).val))]
  simp only [hw,fillRegion_comp hi hs]

theorem prediction_signedPermutation (b : Length.Band) {X : Observable} (hX : Continuous X)
    (n : ℕ) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    prediction b (fun σ => X (σ ∘ signedPermutation π (Stress.direction ∘ s))) n =
      prediction b X n := by
  let θ := signedPermutation π (Stress.direction ∘ s)
  let D := box (n-1)
  let Λ := box (4*n)
  have he (i : Fin 3) : (Stress.direction ∘ s) i = 1 ∨ (Stress.direction ∘ s) i = -1 := by
    cases h : s i <;> simp [Stress.direction,h]
  have hb : MapsBonds θ := signedPermutation_mapsBonds π _ he
  have hi : Function.Bijective θ := signedPermutation_bijective π _ he
  have hs (r : ℕ) : Stable θ (box r) := signedPermutation_stable π _ he r
  have hθ : Continuous (fun σ : Ω => σ ∘ θ) := continuous_pi fun x => continuous_apply (θ x)
  have hu (σ : Ω) : project b D (fun τ => X (τ ∘ θ)) σ = project b D X (σ ∘ θ) := by
    let F : C(Ω,ℝ) := ⟨X,hX⟩
    let G : C(Ω,ℝ) := ⟨fun τ => X (τ ∘ θ),hX.comp hθ⟩
    change (∫ τ, G τ ∂(updateLaw b D σ).toMeasure) =
      ∫ τ, F τ ∂(updateLaw b D (σ ∘ θ)).toMeasure
    rw [integral_updateLaw,integral_updateLaw]
    exact update_expectation_comp b hb hi (hs _) X σ
  let F : C(Ω,ℝ) := ⟨fun σ => |project b D X σ|,(project_continuous b D hX).abs⟩
  let G : C(Ω,ℝ) := ⟨fun σ => F (σ ∘ θ),F.continuous.comp hθ⟩
  calc
    _ = ∫ σ, G σ ∂(cube b n).toMeasure :=
      integral_congr_ae (.of_forall fun σ => congrArg abs (hu σ))
    _ = _ := by
      change (∫ σ, G σ ∂(volumeLaw b Λ 0 XY.aligned).toMeasure) =
        ∫ σ, F σ ∂(volumeLaw b Λ 0 XY.aligned).toMeasure
      rw [integral_volumeLaw,integral_volumeLaw]
      exact Construction.free_expectation_comp b (XY.aligned 0) hb hi (hs _) F

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume
