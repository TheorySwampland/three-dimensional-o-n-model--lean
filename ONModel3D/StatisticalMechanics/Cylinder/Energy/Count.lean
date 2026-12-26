module

public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Low
import Mathlib.Tactic.Linarith

/-! The occupation counts needed by the trivial internal type.
At 4π a single slot may have length two. Its multiplicity vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy

open Real Finset

private theorem unit_sum (m : Occupation → ℕ) (s : Set Occupation) (T : Finset Occupation)
    (hi : ∀ a ∈ T, a ∈ s ∧ m a = 1) (ho : ∀ a ∈ s, a ∉ T → m a = 0) :
    HasSum (fun a : s => m a.val) T.card := by
  have hsum : ∑ a ∈ T, s.indicator m a = T.card := by
    refine (sum_congr rfl (g := fun _ => (1:ℕ)) fun a ha => ?_).trans ?_
    · rw [Set.indicator_of_mem (hi a ha).1, (hi a ha).2]
    simp
  refine (hasSum_subtype_iff_indicator (s := s) (f := m)).mpr ?_
  rw [← hsum]
  refine hasSum_sum_of_ne_finset_zero fun a ha => ?_
  by_cases h : a ∈ s
  · rw [Set.indicator_of_mem h,ho a h ha]
  exact Set.indicator_of_notMem h _

variable {ε : ℝ} (m : Occupation → ℕ)

theorem below (h₀ : m 0 = 1) (h₁ : ∀ a, charge a = 1 → m a = 0)
    (hε : 0 < ε) (hπ : ε < π) :
    HasSum (fun a : {a : Occupation // MatchesMomentum none a ∧
      frequency a ∈ Set.Ioo (-ε) (4*π - ε/2)} => m a.val) 1 := by
  let s := {a : Occupation | MatchesMomentum none a ∧ frequency a ∈ Set.Ioo (-ε) (4*π - ε/2)}
  refine unit_sum m s {0} ?_ ?_
  · intro a ha
    obtain rfl := mem_singleton.mp ha
    refine ⟨⟨by simp [MatchesMomentum], ?_⟩, h₀⟩
    rw [frequency_zero]
    exact ⟨by linarith,by linarith⟩
  intro a ha h
  have hc := charge_below (ha.2.2.trans (by linarith))
  have hn := mt (charge_eq_zero a).mp (mt mem_singleton.mpr h)
  exact h₁ a (by omega)

theorem first (h₁ : ∀ a, charge a = 1 → m a = 0)
    (h₂ : ∀ a, charge a = 2 → m a = 1)
    (he : ∀ a, frequency a ∈ Set.Ioo (4*π - ε) (4*π + ε) ↔ frequency a = 4*π)
    (p : Option Momentum) (T : Finset Occupation)
    (ht : ∀ a, a ∈ T ↔ a ∈ doubles ∧ MatchesMomentum p a) :
    HasSum (fun a : {a : Occupation // MatchesMomentum p a ∧
      frequency a ∈ Set.Ioo (4*π - ε) (4*π + ε)} => m a.val) T.card := by
  refine unit_sum m {a | MatchesMomentum p a ∧ frequency a ∈ Set.Ioo (4*π - ε) (4*π + ε)}
    T ?_ ?_
  · intro a ha
    obtain ⟨hd,hp⟩ := (ht a).mp ha
    obtain ⟨hc,hf⟩ := mem_doubles.mp hd
    exact ⟨⟨hp,(he a).mpr hf⟩, h₂ a hc⟩
  rintro a ⟨hp,hf⟩ ht'
  have hx := (he a).mp hf
  have hn : charge a ≠ 0 := by
    intro hz
    rw [(charge_eq_zero a).mp hz, frequency_zero] at hx
    linarith only [hx,pi_pos]
  have hc : charge a ≠ 2 := fun h => ht' ((ht a).mpr ⟨mem_doubles.mpr ⟨h,hx⟩,hp⟩)
  have hu := charge_low hx.le
  exact h₁ a (by omega)

theorem ten (h₁ : ∀ a, charge a = 1 → m a = 0)
    (h₂ : ∀ a, charge a = 2 → m a = 1)
    (he : ∀ a, frequency a ∈ Set.Ioo (4*π - ε) (4*π + ε) ↔ frequency a = 4*π) :
    HasSum (fun a : {a : Occupation // MatchesMomentum none a ∧
      frequency a ∈ Set.Ioo (4*π - ε) (4*π + ε)} => m a.val) 10 := by
  rw [← doubles_card]
  exact first m h₁ h₂ he none doubles fun _ => by simp [MatchesMomentum]

theorem two (h₁ : ∀ a, charge a = 1 → m a = 0)
    (h₂ : ∀ a, charge a = 2 → m a = 1)
    (he : ∀ a, frequency a ∈ Set.Ioo (4*π - ε) (4*π + ε) ↔ frequency a = 4*π) :
    HasSum (fun a : {a : Occupation // MatchesMomentum (some 0) a ∧
      frequency a ∈ Set.Ioo (4*π - ε) (4*π + ε)} => m a.val) 2 := by
  simpa only [stationary_card] using
    first m h₁ h₂ he (some 0) stationary (fun _ => by simp [mem_stationary, MatchesMomentum])

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy
end
