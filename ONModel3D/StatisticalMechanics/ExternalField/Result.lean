module

public import ONModel3D.StatisticalMechanics.ExternalField.Definition
public import ONModel3D.StatisticalMechanics.ExternalField.Coordinate
public import ONModel3D.StatisticalMechanics.ExternalField.Removal.Joint
public import ONModel3D.StatisticalMechanics.ExternalField.Recovery.Length
public import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Closed

/-! Selection of pure phases and uniform power bounds for vector spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open Filter MeasureTheory
open scoped InnerProductSpace NNReal Topology

open PhaseDiagram

variable {N : ℕ+} {β h : ℝ} {e : Spin N}

/-- The unique stationary state in a positive field, and the maximal phase at zero field. -/
def selectedState (N : ℕ+) : StateFamily N := fun β e h =>
  open Classical in
  if H : 0 < h ∧ ∃ μ, IsSelected β e h μ then H.2.choose else zeroState β e

theorem selectedState_zero (β : ℝ) (e : Spin N) : selectedState N β e 0 = zeroState β e :=
  dite_eq_right fun H => lt_irrefl _ H.1

theorem selectedState_spec (hN : 2 ≤ N.val) (hβ : 0 < β) (e : Spin N) (hh : 0 < h) :
    IsSelected β e h (selectedState N β e h) := by
  have H : 0 < h ∧ ∃ μ, IsSelected β e h μ := ⟨hh, exists_selected hN hβ hh e⟩
  rw [selectedState, dite_eq_left H]
  exact H.2.choose_spec

theorem IsSelected.pure {μ : ProbabilityMeasure (SpinConfiguration N)}
    (hμ : IsSelected β e h μ) :
    μ.toMeasure ∈ Set.extremePoints ℝ≥0
      ((fun ν : ProbabilityMeasure (SpinConfiguration N) => ν.toMeasure) ''
        {ν | IsFieldGibbs β e h ν}) := by
  refine ⟨⟨μ, hμ.gibbs, rfl⟩, ?_⟩
  rintro _ ⟨ν, hν, rfl⟩ _ ⟨ρ, _, rfl⟩ ⟨s, t, hs, _, _, hst⟩
  refine congrArg ProbabilityMeasure.toMeasure (hμ.dominated ν hν s⁻¹ ?_)
  rw [← hst, smul_add, inv_smul_smul₀ hs.ne']
  exact Measure.le_add_right le_rfl

theorem selectsPhases (hN : 2 ≤ N.val) : SelectsPhases (selectedState N) where
  positive _ hβ e _ hh _ := (selectedState_spec hN hβ e hh).eq
  pure _ hβ e _ hh := (selectedState_spec hN hβ e hh).pure
  free _ hβ e _ hh := isFieldFreeLimit_iff.mpr (selectedState_spec hN hβ e hh).free
  transverse _ hβ e _ hh := (selectedState_spec hN hβ e hh).transverse
  zero β hβ e μ := by
    rw [selectedState_zero]
    exact zeroState_iff hβ e μ
  pure_zero β hβ e := by
    rw [selectedState_zero]
    exact zeroState_pure hβ e
  removal := ExternalField.removal
    (fun _ hβ e _ hh => ⟨(selectedState_spec hN hβ e hh).stationary,
      (selectedState_spec hN hβ e hh).gibbs⟩)
    (fun β _ e => selectedState_zero β e)
    (fun _ hβ e _ hh => Recovery.spontaneousMagnetization_le hh
      (selectedState_spec hN hβ e hh).stationary (selectedState_spec hN hβ e hh).gibbs)
    (isClosed_fieldGibbs N) (fun _ _ _ => isFieldGibbs_zero)

theorem selectedState_powerBounds (hN : 2 ≤ N.val) :
    HasPowerBounds (selectedState N) (1/125) (3/314) := by
  refine powerBounds hN (fun β hβ e h hh c μ hμ => ?_) (fun β hβ U e h hh => ?_)
  · obtain ⟨ht, hg⟩ := fieldGibbs_of_periodic_cluster c hμ
    exact (selectedState_spec hN hβ (unit e) hh).unique μ ht hg
  · have hs := (selectedState_spec hN hβ e hh).rotate U
    exact hs.unique _ (selectedState_spec hN hβ _ hh).stationary
      (selectedState_spec hN hβ _ hh).gibbs

/-- Removing a homogeneous field selects the pure phase of maximal magnetization
in its direction. Power bounds at all zero-magnetization temperatures hold
with exponents independent of the number of spin components. -/
theorem selection_and_response :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ N : ℕ+, 2 ≤ N.val →
      ∃ ν : StateFamily N, SelectsPhases ν ∧ HasPowerBounds ν a b :=
  ⟨1/125, 3/314, by norm_num, by norm_num, fun N hN =>
    ⟨selectedState N, selectsPhases hN, selectedState_powerBounds hN⟩⟩

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
