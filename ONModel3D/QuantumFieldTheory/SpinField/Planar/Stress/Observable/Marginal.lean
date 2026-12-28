module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Density
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Realization
import ONModel3D.StatisticalMechanics.CenterPlane.Observed

/-!
# A bounded density on the observed sites

Restrict the original probability to the sigma algebra of a set of sites.
Use only events invariant under the internal orthogonal group. The density
therefore has both the original support and the internal scalar symmetry.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open MeasureTheory StatisticalMechanics.CenterPlane

namespace WallDensity

@[instance_reducible] private def scalarObserved (S : Set Site) : MeasurableSpace (SpinConfiguration 2) where
  MeasurableSet' E := MeasurableSet[observed 2 S] E ∧
    ∀ O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2, ∀ σ τ : SpinConfiguration 2,
      (∀ x, (τ x).val = O (σ x).val) → (τ ∈ E ↔ σ ∈ E)
  measurableSet_empty := ⟨@MeasurableSet.empty _ (observed 2 S), fun _ _ _ _ => Iff.rfl⟩
  measurableSet_compl _ h := ⟨h.1.compl, fun O σ τ e => not_congr (h.2 O σ τ e)⟩
  measurableSet_iUnion _ h := by
    refine ⟨MeasurableSet.iUnion fun i => (h i).1, fun O σ τ e => ?_⟩
    simp only [Set.mem_iUnion]
    exact exists_congr fun i => (h i).2 O σ τ e

private theorem scalarObserved_le (S : Set Site) : scalarObserved S ≤ observed 2 S :=
  fun _ h => h.1

private theorem scalarObservable_measurable {S : Set Site} {X : Observable}
    (hX : IsScalarProbe X) (hx : DependsOn X S) : Measurable[scalarObserved S] X := by
  intro E hE
  refine ⟨measurable_observed hX.bounded.1 hx hE, fun O σ τ h => ?_⟩
  rw [Set.mem_preimage, Set.mem_preimage, hX.orthogonal O σ τ h]

private def scalarOn (S : Set Site) : Submodule ℝ Observable where
  carrier := {X | IsScalarProbe X ∧ DependsOn X S}
  zero_mem' := ⟨.zero, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro X Y ⟨hX, hx⟩ ⟨hY, hy⟩
    refine ⟨hX.add hY, ?_⟩
    intro σ τ e
    simp only [Pi.add_apply, hx e, hy e]
  smul_mem' := by
    rintro a X ⟨hX, hx⟩
    refine ⟨hX.smul a, ?_⟩
    intro σ τ e
    simp only [Pi.smul_apply, hx e]

variable {c : Part} {U : Observable} {L : Observable → Tensor} {C : ℝ}

private def entry (h : IsTensorDual c U L) (S : Set Site) (i j : Fin 3) :
    scalarOn S →ₗ[ℝ] ℝ where
  toFun X := L X.val i j
  map_add' X Y := by
    change L (X.val + Y.val) i j = _
    rw [h.map_add X.property.1 Y.property.1]
    rfl
  map_smul' a X := by
    change L (a • X.val) i j = _
    rw [h.map_smul X.property.1]
    rfl

theorem exists_on (h : IsTensorDual c U L) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (S : Set Site) (hS : ∃ r, S ⊆ (box r : Set Site)) (i j : Fin 3) (hC : 0 ≤ C)
    (hb : ∀ X, IsScalarProbe X → DependsOn X S →
      |L X i j| ≤ C * ∫ σ, |X σ| ∂μ.toMeasure) :
    ∃ d : Observable, IsScalarProbe d ∧ DependsOn d S ∧ (∀ σ, |d σ| ≤ C) ∧
      ∀ X, IsScalarProbe X → DependsOn X S →
        L X i j = ∫ σ, d σ * X σ ∂μ.toMeasure := by
  let hm := (scalarObserved_le S).trans (observed_le 2 S)
  let : IsProbabilityMeasure (μ.toMeasure.trim hm) := by
    constructor
    rw [trim_measurableSet_eq hm (@MeasurableSet.univ _ (scalarObserved S)), measure_univ]
  let μ₀ := μ.toMeasure.trim hm
  let m : MeasurableSpace (SpinConfiguration 2) := scalarObserved S
  have hmeas (v : scalarOn S) : Measurable[scalarObserved S] v.val :=
    scalarObservable_measurable v.property.1 v.property.2
  have hbound (v : scalarOn S) : |entry h S i j v| ≤
      C * ∫ σ, |v.val σ| ∂μ₀ := by
    exact (hb v.val v.property.1 v.property.2).trans_eq (congrArg (C * ·)
      (integral_trim hm (continuous_abs.measurable.comp (hmeas v)).stronglyMeasurable))
  obtain ⟨d, hd, hdC, hdX⟩ := exists_density_of_bound (μ := μ₀)
    (scalarOn S) (entry h S i j)
    (fun v => ⟨hmeas v, v.property.1.bounded.2⟩) hC hbound
  have hs := dependsOn_of_observed (hd.mono (scalarObserved_le S) le_rfl)
  obtain ⟨r, hr⟩ := hS
  have hscalar : IsScalarProbe d := by
    refine ⟨⟨hd.mono hm le_rfl, C, hdC⟩, ⟨r, hs.mono hr⟩, ?_⟩
    intro O σ τ e
    exact ((hd (measurableSet_singleton (d σ))).2 O σ τ e).mpr rfl
  refine ⟨d, hscalar, hs, hdC, ?_⟩
  intro X hX hx
  let v : scalarOn S := ⟨X, hX, hx⟩
  exact (hdX v).trans (integral_trim hm (hd.mul (hmeas v)).stronglyMeasurable).symm

end WallDensity
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
