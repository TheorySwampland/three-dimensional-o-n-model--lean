module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Normal
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallGeometry
import ONModel3D.StatisticalMechanics.PhaseDiagram.Torus

/-! The first absolute prediction at an arbitrary coupling is invariant
under every coordinate reflection of the observable. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress Stress.Fixed Stress.Fixed.Construction
open Critical NonGaussian StatisticalMechanics MeasureTheory
open OrderedPhase.Wall
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {β : ℝ}

private theorem fill_comp {Λ : Finset Site} {θ : Site → Site} (hi : Function.Bijective θ)
    (hs : Stable θ Λ) (σ : SpinConfiguration 2) (η : Pattern 2 Λ) :
    fillRegion Λ (σ ∘ θ) (η ∘ restrictSite hi hs) = fillRegion Λ σ η ∘ θ := by
  funext x
  by_cases hx : x ∈ Λ
  · simp only [fillRegion,Function.comp_apply,dite_eq_left hx,dite_eq_left ((hs x).mpr hx)]
    rfl
  · simp only [fillRegion,Function.comp_apply,dite_eq_right hx,
      dite_eq_right (mt (hs x).mp hx)]

theorem update_comp {Λ : Finset Site} {θ : Site → Site} (hb : MapsBonds θ)
    (hi : Function.Bijective θ) (hs : Stable θ Λ) (X : Observable) (σ : SpinConfiguration 2) :
    finiteExpectation β Λ (fun x => (σ x).val) (fun η => X (fillRegion Λ σ η ∘ θ)) =
      finiteExpectation β Λ (fun x => ((σ ∘ θ) x).val)
        (fun η => X (fillRegion Λ (σ ∘ θ) η)) := by
  have hw (η : Pattern 2 Λ) :
      ONModel3D.weight β Λ (fun x => ((σ ∘ θ) x).val) (η ∘ restrictSite hi hs) =
      ONModel3D.weight β Λ (fun x => (σ x).val) η := by
    rw [PhaseDiagram.Pressure.weight_energy,PhaseDiagram.Pressure.weight_energy,
      fill_comp hi hs,incident_energy_comp hb hi hs]
  have hg (F : Pattern 2 Λ → ℝ) :
      (∫ η, F (η ∘ restrictSite hi hs) ∂reference 2 Λ) = ∫ η, F η ∂reference 2 Λ :=
    PhaseDiagram.integral_spinProduct_reindex (restrictSite hi hs) F
  simp only [finiteExpectation]
  rw [← hg (fun η => X (fillRegion Λ (σ ∘ θ) η) *
      ONModel3D.weight β Λ (fun x => ((σ ∘ θ) x).val) η),
    ← hg (ONModel3D.weight β Λ (fun x => ((σ ∘ θ) x).val))]
  simp only [hw,fill_comp hi hs]

/-- The two averages written with the finite Gibbs weights. -/
theorem prediction_finite {X : Observable} (hX : Measurable X) (n : ℕ) :
    prediction β X n = finiteExpectation (N := 2) β (box (4*n)) 0 (fun η =>
      |finiteExpectation β (box (n-1)) (fun x => (fillRegion (box (4*n)) (exterior 0) η x).val)
        (fun ξ => X (fillRegion (box (n-1)) (fillRegion (box (4*n)) (exterior 0) η) ξ))|) := by
  have hg : Measurable (gibbsAverage β (box (n-1)) X) :=
    (StronglyMeasurable.integral_kernel (κ := specification 2 β (box (n-1)))
      hX.stronglyMeasurable).measurable
  have hm : Measurable (fun σ => |gibbsAverage β (box (n-1)) X σ|) :=
    continuous_abs.measurable.comp hg
  rw [prediction,freeCube,volumeLaw,ProbabilityMeasure.toMeasure_map,
    integral_map (StatisticalMechanics.continuous_fill _ _).measurable.aemeasurable
        hm.aestronglyMeasurable,
    integral_patternLaw]
  simp only [gibbsAverage_finite hX]

theorem prediction_signed {X : Observable} (hX : Measurable X) (n : ℕ)
    (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    prediction β (fun σ => X (σ ∘ signedPermutation π (direction ∘ s))) n = prediction β X n := by
  let θ := signedPermutation π (direction ∘ s)
  have he : ∀ i, (direction ∘ s) i = 1 ∨ (direction ∘ s) i = -1 := by
    intro i
    cases h : s i <;> simp [direction,h]
  have hb : MapsBonds θ := signedPermutation_mapsBonds π _ he
  have hi : Function.Bijective θ := signedPermutation_bijective π _ he
  have hs (r) : Stable θ (box r) := signedPermutation_stable π _ he r
  let F (σ : SpinConfiguration 2) := |finiteExpectation β (box (n - 1))
    (fun x => (σ x).val) (fun η => X (fillRegion (box (n - 1)) σ η))|
  have hc : Continuous (fun σ : SpinConfiguration 2 => σ ∘ θ) :=
    continuous_pi fun x => continuous_apply (θ x)
  have hm : Measurable (fun σ => X (σ ∘ θ)) := hX.comp hc.measurable
  change prediction β (fun σ => X (σ ∘ θ)) n = _
  rw [prediction_finite hm,prediction_finite hX]
  refine Eq.trans ?_ (Construction.free_expectation_comp β (exterior 0 0)
    hb hi (hs (4 * n)) F)
  apply congrArg (finiteExpectation _ _ _)
  funext ω
  exact congrArg abs (update_comp hb hi (hs (n - 1)) X _)

theorem prediction_mirror {X : Observable} (hX : Measurable X) (r : ℕ) (n : Normal) :
    prediction β (fun σ => X (σ ∘ n.mirror 0)) r = prediction β X r := by
  obtain ⟨π,s,h⟩ := mirror_signedPermutation n
  rw [h,prediction_signed hX]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
end
