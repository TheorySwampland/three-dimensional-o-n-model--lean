module

public import ONModel3D.StatisticalMechanics.FixedCenter.Limit
public import ONModel3D.StatisticalMechanics.FixedCenter.Sign
public import ONModel3D.StatisticalMechanics.FixedCenter.Rotor
public import ONModel3D.StatisticalMechanics.Reduction
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Maximal

/-! The ordinary fixed-center free cube law through four components.
The uniqueness statement for arbitrary Gibbs measures is separate.
See center-plane/twoblock.md, lines 28–41. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Radial

variable {N : ℕ+} {β : ℝ}

theorem free_of_zero_of_le_four (hN : N.val ≤ 4) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) :
    IsFreeBoundaryState β (isotropicState N β) := by
  have hn : 1 ≤ N.val := N.property
  have casesN : ∀ n : ℕ, 1 ≤ n → n ≤ 4 → n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by
    intro n h hh
    omega
  rcases casesN N.val hn hN with h | h | h | h
  · have he : N = 1 := PNat.eq h
    subst N
    exact free_of_unique fun _ hg =>
      (unique_gibbs_one_of_zero hβ.le hz) hg (isotropicState_spec 1 β).2.1
  · have he : N = 2 := PNat.eq h
    subst N
    exact free_of_split (D := splitTwo) ordered_signs ordered_signs mirrors_two (by decide) hβ hz
  · have he : N = 3 := PNat.eq h
    subst N
    exact free_of_split (D := splitThree) ordered_signs ordered_rotors mirrors_three
      (by decide) hβ hz
  · have he : N = 4 := PNat.eq h
    subst N
    exact free_of_split (D := splitFour) ordered_rotors ordered_rotors mirrors_four
      (by decide) hβ hz

theorem free_of_le_critical_of_le_four (hN : N.val ≤ 4) (hβ : 0 < β)
    (hb : β ≤ criticalBeta N) : IsFreeBoundaryState β (isotropicState N β) := by
  by_cases h : N.val = 1
  · have he : N = 1 := PNat.eq h
    subst N
    exact free_of_unique fun _ hg =>
      (unique_gibbs_one_of_le hβ.le hb) hg (isotropicState_spec 1 β).2.1
  have hn : 1 ≤ N.val := N.property
  exact free_of_zero_of_le_four hN hβ (zero_of_le_critical_of_two_le (lt_of_le_of_ne hn (Ne.symm h)) hβ hb)

theorem exists_unique_critical_free_state_of_le_four (N : ℕ+) (hN : N.val ≤ 4) :
    ∃! ν : ProbabilityMeasure (SpinConfiguration N), IsFreeBoundaryState (criticalBeta N) ν :=
  let h := free_of_le_critical_of_le_four hN (criticalBeta_pos N) le_rfl
  ⟨_,h,fun _ hμ => free_unique hμ h⟩

def criticalState (N : ℕ+) (hN : N.val ≤ 4) : CriticalState N :=
  ⟨isotropicState N (criticalBeta N),
    free_of_le_critical_of_le_four hN (criticalBeta_pos N) le_rfl⟩

theorem critical_stationary (N : ℕ+) (hN : N.val ≤ 4) :
    IsTranslationInvariant (criticalState N hN).val :=
  (isotropicState_spec N (criticalBeta N)).1

theorem critical_stationary_unique (hN : N.val ≤ 4)
    {μ : ProbabilityMeasure (SpinConfiguration N)} (ht : IsTranslationInvariant μ) :
    IsGibbsState (criticalBeta N) μ ↔ μ = (criticalState N hN).val := by
  refine ⟨fun hg => ?_,fun he => he.symm ▸ free_isGibbs (criticalState N hN).property⟩
  by_cases h : N.val = 1
  · have he : N = 1 := PNat.eq h
    subst N
    exact (unique_gibbs_one_of_le (criticalBeta_nonneg 1) le_rfl) hg
      (free_isGibbs (criticalState 1 hN).property)
  have hn : 1 ≤ N.val := N.property
  exact stationary_eq_of_le_critical_of_two_le (lt_of_le_of_ne hn (Ne.symm h)) (criticalBeta_pos N) le_rfl ht hg

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
end
