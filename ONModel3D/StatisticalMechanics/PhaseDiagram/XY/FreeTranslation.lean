module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Free
public import ONModel3D.StatisticalMechanics.PhaseDiagram.IsotropicLimit

/-! Translation covariance of free volumes and stationarity of the
two-component free state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

variable {β : ℝ}

theorem free_field_move {N : ℕ+} (a : Site) (Λ : Finset Site) (η : Pattern N Λ) (x : Site) :
    field (move a Λ) 0 (movePattern N a Λ η) (a+x) = field Λ 0 η x := by
  by_cases h : x ∈ Λ
  · rw [field,field,dite_eq_left ((mem_move a x).mpr h),dite_eq_left h]
    exact congrArg Subtype.val (movePattern_apply a Λ η ⟨x,h⟩)
  · simp [field,mem_move,h]

theorem free_weight_move {N : ℕ+} (β : ℝ) (a : Site) (Λ : Finset Site) (η : Pattern N Λ) :
    weight β (move a Λ) 0 (movePattern N a Λ η) = weight β Λ 0 η := by
  let u := field (move a Λ) 0 (movePattern N a Λ η)
  change Real.exp (β * ∑ e ∈ incidentBonds (move a Λ),
    ⟪u e.1,u (e.1 + Pi.single e.2 1)⟫_ℝ) = _
  rw [← sum_move_incident]
  simp only [u,add_assoc,free_field_move]
  rfl

theorem translate_free_volume {N : ℕ+} (β : ℝ) (a : Site) (Λ : Finset Site)
    (σ : SpinConfiguration N) :
    translate a (volumeLaw β (move a Λ) 0 σ) = volumeLaw β Λ 0 (shift a σ) := by
  apply ext_of_observe
  intro S F
  let G := (observe F).comp ⟨_,continuous_shift a⟩
  rw [integral_translate _ _ (observe F).continuous]
  change (∫ τ, G τ ∂(volumeLaw β (move a Λ) 0 σ).toMeasure) = _
  rw [integral_volumeLaw,integral_volumeLaw]
  unfold finiteExpectation
  dsimp only
  rw [← integral_movePattern a Λ,← integral_movePattern a Λ (weight β (move a Λ) 0)]
  simp only [G,ContinuousMap.comp_apply,ContinuousMap.coe_mk,shift_fill,free_weight_move]

theorem eventually_subset_move {ι : Type*} {l : Filter ι} {Ω : ι → Finset Site}
    (hΩ : ∀ T : Finset Site, ∀ᶠ i in l, T ⊆ Ω i) (a : Site) (S : Finset Site) :
    ∀ᶠ i in l, S ⊆ move a (Ω i) := by
  filter_upwards [hΩ (move (-a) S)] with i hi x hx
  have hh := hi ((mem_move (-a) x).mpr hx)
  simpa using (mem_move a (-a+x)).mpr hh

theorem freeState_stationary (hβ : 0 ≤ β) : IsTranslationInvariant (freeState β) := by
  apply (translationInvariant_iff _).mpr
  intro a
  have ht := tendsto_freeLaw hβ (Ω := fun r => move a (box r))
    (eventually_subset_move eventually_subset_box a)
  apply tendsto_nhds_unique (((continuous_translate a).tendsto _).comp ht)
  exact (tendsto_freeLaw hβ eventually_subset_box).congr'
    (Eventually.of_forall fun r => (translate_free_volume β a (box r) aligned).symm)

theorem freeState_isotropic (hβ : 0 ≤ β) : IsIsotropic (freeState β) :=
  fun U => rotate_free U (freeState_free hβ)

theorem freeState_eq_isotropic (hβ : 0 ≤ β) (hu : UniqueIsotropic 2 β) :
    freeState β = isotropicState 2 β :=
  hu.eq (freeState_stationary hβ) (freeState_gibbs β) (freeState_isotropic hβ)

theorem freeState_eq_average (hβ : 0 ≤ β) (hu : UniqueIsotropic 2 β) :
    freeState β = orthogonalAverage (plusState β) :=
  (freeState_eq_isotropic hβ hu).trans (hu.average_eq (plus_stationary hβ) (plus_gibbs β)).symm

/-- The free state at the actual two-component threshold, with its full
stationarity and DLR properties. -/
def criticalState : CriticalState 2 :=
  ⟨freeState (criticalBeta 2),freeState_free (criticalBeta_nonneg 2)⟩

theorem criticalState_spec : IsTranslationInvariant criticalState.val ∧
    IsGibbsState (criticalBeta 2) criticalState.val ∧ IsIsotropic criticalState.val :=
  ⟨freeState_stationary (criticalBeta_nonneg 2),freeState_gibbs _,
   freeState_isotropic (criticalBeta_nonneg 2)⟩

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
