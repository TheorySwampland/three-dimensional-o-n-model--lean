module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Free
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallGeometry
import ONModel3D.StatisticalMechanics.PhaseDiagram.Torus

/-!
# Cubic invariance of the free prediction

The inner update uses the actual exterior configuration. The outer cube
has zero exterior vectors and a spatially constant extension. Both changes
of variables apply to the finite-expectation formulas before taking limits.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical NonGaussian StatisticalMechanics MeasureTheory
open OrderedPhase.Wall
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

private theorem fillRegion_comp {Λ : Finset Site} {θ : Site → Site} (hi : Function.Bijective θ)
    (hs : Stable θ Λ) (σ : SpinConfiguration 2) (η : Pattern 2 Λ) :
    fillRegion Λ (σ ∘ θ) (η ∘ restrictSite hi hs) = fillRegion Λ σ η ∘ θ := by
  funext x
  by_cases hx : x ∈ Λ
  · simp only [fillRegion, Function.comp_apply, dite_eq_left hx, dite_eq_left ((hs x).mpr hx)]
    rfl
  · simp only [fillRegion, Function.comp_apply, dite_eq_right hx,
      dite_eq_right (mt (hs x).mp hx)]

theorem update_expectation_comp {Λ : Finset Site} {θ : Site → Site} (hb : MapsBonds θ)
    (hi : Function.Bijective θ) (hs : Stable θ Λ) (X : Observable) (σ : SpinConfiguration 2) :
    finiteExpectation betaChi Λ (fun x => (σ x).val) (fun η => X (fillRegion Λ σ η ∘ θ)) =
      finiteExpectation betaChi Λ (fun x => ((σ ∘ θ) x).val)
        (fun η => X (fillRegion Λ (σ ∘ θ) η)) := by
  have hw (η : Pattern 2 Λ) :
      ONModel3D.weight betaChi Λ (fun x => ((σ ∘ θ) x).val) (η ∘ restrictSite hi hs) =
      ONModel3D.weight betaChi Λ (fun x => (σ x).val) η := by
    rw [PhaseDiagram.Pressure.weight_energy, PhaseDiagram.Pressure.weight_energy,
      fillRegion_comp hi hs, incident_energy_comp hb hi hs]
  have hg (F : Pattern 2 Λ → ℝ) :
      (∫ η, F (η ∘ restrictSite hi hs) ∂reference 2 Λ) = ∫ η, F η ∂reference 2 Λ :=
    PhaseDiagram.integral_spinProduct_reindex (restrictSite hi hs) F
  simp only [finiteExpectation]
  rw [← hg (fun η => X (fillRegion Λ (σ ∘ θ) η) *
      ONModel3D.weight betaChi Λ (fun x => ((σ ∘ θ) x).val) η),
    ← hg (ONModel3D.weight betaChi Λ (fun x => ((σ ∘ θ) x).val))]
  simp only [hw, fillRegion_comp hi hs]

theorem prediction_signedPermutation (X : Observable) (n : ℕ)
    (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    prediction (fun σ => X (σ ∘ signedPermutation π (direction ∘ s))) n = prediction X n := by
  let θ := signedPermutation π (direction ∘ s)
  have he : ∀ i, (direction ∘ s) i = 1 ∨ (direction ∘ s) i = -1 := by
    intro i
    cases h : s i <;> simp [direction, h]
  have hb : MapsBonds θ := signedPermutation_mapsBonds π _ he
  have hi : Function.Bijective θ := signedPermutation_bijective π _ he
  have hs (r) : Stable θ (box r) := signedPermutation_stable π _ he r
  let F (σ : SpinConfiguration 2) := |finiteExpectation betaChi (box (n - 1))
    (fun x => (σ x).val) (fun η => X (fillRegion (box (n - 1)) σ η))|
  refine Eq.trans ?_ (Construction.free_expectation_comp betaChi (exterior 0 0)
    hb hi (hs (4 * n)) F)
  apply congrArg (finiteExpectation _ _ _)
  funext ω
  exact congrArg abs (update_expectation_comp hb hi (hs (n - 1)) X _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
