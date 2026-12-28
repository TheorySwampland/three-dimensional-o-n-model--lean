module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.TV

/-! # Testing two endpoints of a single conditional law

The same function is evaluated with a shared configuration and with
independent configurations. Its arguments need only depend on the two
indicated finite spin windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open Gap.Report (Test)

theorem gap_bound (P : Measure (SpinConfiguration 2)) [IsProbabilityMeasure P]
    {A B : Finset Site} {f : SpinConfiguration 2 → SpinConfiguration 2 → ℝ}
    (hf : Test (Function.uncurry f) 1)
    (ha : ∀ τ, DependsOn (fun σ => f σ τ) (A : Set Site))
    (hb : ∀ σ, DependsOn (f σ) (B : Set Site)) :
    (∫ σ, f σ σ ∂P) - (∫ τ, ∫ σ, f σ τ ∂P ∂P) ≤ Endpoint.gap P A B := by
  let z : SpinConfiguration 2 := fun _ => ⟨EuclideanSpace.single 0 1,
    mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0)⟩
  let g (p : Pattern 2 A × Pattern 2 B) := f (fillRegion A z p.1) (fillRegion B z p.2)
  have hg : Test g 1 :=
    hf.comp ((continuous_fill A z).measurable.prodMap (continuous_fill B z).measurable)
  have he (σ τ : SpinConfiguration 2) : g (read A σ,read B τ) = f σ τ := by
    refine Eq.trans (ha (fillRegion B z (read B τ)) (x := fillRegion A z (read A σ))
      (y := σ) ?_) (hb σ ?_)
    · exact fun i hi => dite_eq_left (show i ∈ A from hi)
    · exact fun i hi => dite_eq_left (show i ∈ B from hi)
  have hA := (continuous_read (N := 2) A).measurable
  have hB := (continuous_read (N := 2) B).measurable

  have hu : (∫ p, g p ∂Endpoint.jointSpins P A B) = ∫ σ, f σ σ ∂P := by
    rw [Endpoint.jointSpins,integral_map_of_stronglyMeasurable (hA.prodMk hB) hg.1.stronglyMeasurable]
    exact integral_congr_ae (.of_forall fun σ => he σ σ)
  have hv : (∫ p, g p ∂Endpoint.separateSpins P A B) =
      ∫ τ, ∫ σ, f σ τ ∂P ∂P := by
    rw [Endpoint.separateSpins,Measure.map_prod_map _ _ hA hB,
      integral_map_of_stronglyMeasurable (hA.prodMap hB) hg.1.stronglyMeasurable]
    refine Eq.trans ?_ (integral_prod_symm (Function.uncurry f) (hf.integrable (P.prod P)))
    exact integral_congr_ae (.of_forall fun p => he p.1 p.2)
  have : IsProbabilityMeasure (Endpoint.jointSpins P A B) :=
    (Measure.isProbabilityMeasure_map_iff (hA.prodMk hB).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map (read A)) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map (read B)) :=
    (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Endpoint.separateSpins P A B) := by
    unfold Endpoint.separateSpins
    infer_instance
  rw [← hu,← hv]
  exact (le_abs_self _).trans ((hg.variation).trans_eq (one_mul _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation
end
