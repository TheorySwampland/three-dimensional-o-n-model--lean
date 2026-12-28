module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Realization
public import ONModel3D.StatisticalMechanics.CenterPlane.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear

/-!
# A signed density localized on the observed sites

The representing function is obtained in the sigma algebra generated
by the specified sites. The bound holds everywhere after choosing
the bounded representative.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open StatisticalMechanics.CenterPlane MeasureTheory

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable}
    {S : Set Site} {C : ℝ}

private def onSites (S : Set Site) : Submodule ℝ Observable where
  carrier := {F | IsBoundedObservable F ∧ DependsOn F S}
  zero_mem' := ⟨.of_continuous continuous_const, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro F G ⟨hF, hf⟩ ⟨hG, hg⟩
    exact ⟨hF.add hG, fun _ _ e => congrArg₂ (· + ·) (hf e) (hg e)⟩
  smul_mem' := by
    rintro a F ⟨hF, hf⟩
    exact ⟨hF.smul a, fun _ _ e => congrArg (a * ·) (hf e)⟩

private def entry (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : Set Site)
    (hX : IsBoundedObservable X) : onSites S →ₗ[ℝ] ℝ where
  toFun F := ∫ σ, X σ * F.val σ ∂ν.toMeasure
  map_add' F G := by
    simp only [Submodule.coe_add, Pi.add_apply, mul_add]
    exact integral_add ((hX.mul F.property.1).integrable ν) ((hX.mul G.property.1).integrable ν)
  map_smul' a F := by
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_left_comm (X _) a,
      integral_const_mul, RingHom.id_apply]

theorem localized_density (hX : IsBoundedObservable X) (hC : 0 ≤ C)
    (h : ∀ F, IsBoundedObservable F → DependsOn F S →
      |∫ σ, X σ * F σ ∂ν.toMeasure| ≤ C * ∫ σ, |F σ| ∂μ.toMeasure) :
    ∃ g : Observable, IsBoundedObservable g ∧ DependsOn g S ∧ (∀ σ, |g σ| ≤ C) ∧
      ∀ F, IsBoundedObservable F → DependsOn F S →
        (∫ σ, X σ * F σ ∂ν.toMeasure) = ∫ σ, g σ * F σ ∂μ.toMeasure := by
  let hm := observed_le 2 S
  let : IsProbabilityMeasure (μ.toMeasure.trim hm) := by
    constructor
    rw [trim_measurableSet_eq hm (@MeasurableSet.univ _ (observed 2 S)), measure_univ]
  let μ₀ := μ.toMeasure.trim hm
  let m : MeasurableSpace (SpinConfiguration 2) := observed 2 S
  have hmeas (v : onSites S) : Measurable[observed 2 S] v.val :=
    measurable_observed v.property.1.1 v.property.2
  have hb (v : onSites S) : |entry ν S hX v| ≤ C * ∫ σ, |v.val σ| ∂μ₀ :=
    (h _ v.property.1 v.property.2).trans_eq (congrArg (C * ·)
      (integral_trim hm (continuous_abs.measurable.comp (hmeas v)).stronglyMeasurable))
  obtain ⟨g, hg, hgC, hread⟩ := WallDensity.exists_density_of_bound (μ := μ₀)
    (onSites S) (entry ν S hX) (fun v => ⟨hmeas v, v.property.1.2⟩) hC hb
  refine ⟨g, ⟨hg.mono hm le_rfl, C, hgC⟩, dependsOn_of_observed hg, hgC, ?_⟩
  intro F hF hf
  let v : onSites S := ⟨F,hF,hf⟩
  exact (hread v).trans (integral_trim hm (hg.mul (hmeas v)).stronglyMeasurable).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
