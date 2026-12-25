module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Free

/-! Restriction of the free response at arbitrary squared radii. When the
radii vanish off a subvolume, all exterior bonds drop out of the integral.
For general nonnegative radii, cutting them off gives the volume comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY XY.Current
open NonGaussian.Bridge

variable {β : ℝ} (hβ : 0 ≤ β) {Λ U : Finset Site}

private theorem weight_restrict (h : U ⊆ Λ) (q : Site → ℝ) (hq : ∀ x, x ∉ U → q x = 0)
    (x : ↥Λ → Circle) :
    angleWeight (freeGraph hβ Λ).charge ((freeGraph hβ Λ).weaken (fun i => q i.val)) 1 x =
      angleWeight (freeGraph hβ U).charge ((freeGraph hβ U).weaken (fun i => q i.val)) 1
        (Finset.restrict₂ (π := fun _ => Circle) h x) := by
  rw [angleWeight, angleWeight]
  apply congrArg Real.exp
  have hi : (internalBonds U : Set LatticeBond) ⊆ internalBonds Λ :=
    Finset.coe_subset.mpr (internal_mono h)
  refine (Fintype.sum_of_injective (Set.inclusion hi) (Set.inclusion_injective hi)
    _ _ ?_ (fun _ => rfl)).symm
  intro e he
  have hn : ¬(e.val.1 ∈ U ∧ target e.val ∈ U) :=
    fun hm => he ⟨⟨e.val, mem_internal.mpr hm⟩, rfl⟩
  by_cases hx : e.val.1 ∈ U
  · simp [Graph.weaken, freeGraph, hq _ (not_and.mp hn hx)]
  · simp [Graph.weaken, freeGraph, hq _ hx]

private theorem coefficient_restrict (h : U ⊆ Λ) (q : Site → ℝ) (hq : ∀ x, x ∉ U → q x = 0)
    (p : XY.Charge ↥U) :
    coefficient (freeGraph hβ Λ).charge ((freeGraph hβ Λ).weaken (fun i => q i.val))
        (extendCharge h p) =
      coefficient (freeGraph hβ U).charge ((freeGraph hβ U).weaken (fun i => q i.val)) p := by
  have he : product ↥U = (product ↥Λ).map (Finset.restrict₂ (π := fun _ => Circle) h) :=
    isProjectiveMeasureFamily_pi (fun _ : Site => uniform) Λ U h
  have hf : Continuous fun x => re (p x) *
      angleWeight (freeGraph hβ U).charge ((freeGraph hβ U).weaken (fun i => q i.val)) 1 x :=
    (continuous_re.comp (map_continuous p)).mul (continuous_angleWeight _ _ _)
  rw [coefficient, coefficient, he, integral_map
    (Finset.measurable_restrict₂ (X := fun _ => Circle) h).aemeasurable hf.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  rw [weight_restrict hβ h q hq]
  rfl

/-- Cutting off every radius outside the subvolume gives its exact response,
including the two endpoint factors and the partition function. -/
theorem response_restrict (h : U ⊆ Λ) (q : Site → ℝ) (hq : ∀ x, x ∉ U → q x = 0)
    (a b : ↥Λ) (ha : a.val ∈ U) (hb : b.val ∈ U) :
    response (freeGraph hβ Λ) (fun i => q i.val) a b =
      response (freeGraph hβ U) (fun i => q i.val) ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by
  let p : XY.Charge ↥U := evaluation ⟨a.val, ha⟩ / evaluation ⟨b.val, hb⟩
  have he : evaluation a / evaluation b = extendCharge h p := DFunLike.ext _ _ fun _ => rfl
  have h1 : (1 : XY.Charge ↥Λ) = extendCharge h 1 := DFunLike.ext _ _ fun _ => rfl
  rw [response, response, fourier, fourier, he, ← coefficient_one, ← coefficient_one, h1,
    coefficient_restrict hβ h q hq, coefficient_restrict hβ h q hq]

/-- At nonnegative radii the response increases with the ambient volume. -/
theorem response_subset (h : U ⊆ Λ) (q : Site → ℝ) (hq : 0 ≤ q)
    (a b : ↥Λ) (ha : a.val ∈ U) (hb : b.val ∈ U) :
    response (freeGraph hβ U) (fun i => q i.val) ⟨a.val, ha⟩ ⟨b.val, hb⟩ ≤
      response (freeGraph hβ Λ) (fun i => q i.val) a b := by
  let r := (U : Set Site).indicator q
  have hr : ∀ x, x ∉ U → r x = 0 := fun _ hx => Set.indicator_of_notMem hx q
  have he : (fun i : ↥U => q i.val) = fun i => r i.val :=
    funext fun i => (Set.indicator_of_mem i.property q).symm
  rw [he, ← response_restrict hβ h r hr a b ha hb]
  apply response_mono
  intro i
  by_cases hi : i.val ∈ U
  · exact (Set.indicator_of_mem hi q).le
  · exact (hr _ hi).le.trans (hq _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint
end
