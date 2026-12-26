module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Halt
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Stop

/-! The common clock on the tree of reports, positive/single.md. Conditions apply up to and
including the start of a step. A frozen observation uses the number of steps already taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Finset MeasureTheory
open Report (Record Known Same)
open Schatten (live clock live_anti clock_le clock_pred)

variable {K : ℕ} {act : ℕ → Record K → Prop} {k l : ℕ} {ξ ξ' : Record K}

theorem clock_lt_iff : k < clock act l ξ ↔ k < l ∧ live act k ξ := by
  classical
  constructor
  · intro hk
    obtain h | ⟨i,hi,h,h'⟩ := clock_pred (act := act) (k := l) (ω := ξ)
    · omega
    · exact ⟨by omega,live_anti (by omega : k ≤ i) h⟩
  · rintro ⟨hl,h⟩
    rw [clock]
    have hsub : range (k+1) ⊆ {i ∈ range l | live act i ξ} := by
      intro i hi
      have hi' : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
      exact mem_filter.mpr ⟨mem_range.mpr (hi'.trans_lt hl),live_anti hi' h⟩
    have h₁ := card_le_card hsub
    rw [card_range] at h₁
    exact h₁

theorem clock_eq_min (hkl : k ≤ l) : clock act k ξ = min k (clock act l ξ) := by
  apply eq_of_forall_lt_iff
  intro i
  rw [clock_lt_iff,lt_min_iff,clock_lt_iff]
  exact ⟨fun ⟨h,ha⟩ => ⟨h,h.trans_le hkl,ha⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem known_live (hact : ∀ j, Known j (act j)) (k : ℕ) : Known k (live act k) :=
  fun ξ ξ' h => propext ⟨fun h₁ j hj => (hact j ξ ξ' (h.mono hj)) ▸ h₁ j hj,
    fun h₁ j hj => (hact j ξ ξ' (h.mono hj)).symm ▸ h₁ j hj⟩

theorem known_less (hact : ∀ j, Known j (act j)) (k : ℕ) :
    Known k (fun ξ => k < clock act K ξ) := by
  intro ξ ξ' h
  dsimp only
  rw [clock_lt_iff,clock_lt_iff,known_live hact k ξ ξ' h]

theorem known_time (hact : ∀ j, Known j (act j)) (l k : ℕ) :
    Known k (fun ξ => clock act l ξ = k) := by
  intro ξ ξ' h
  have h₁ (i : ℕ) (hi : i ≤ k) : i < clock act l ξ ↔ i < clock act l ξ' := by
    rw [clock_lt_iff,clock_lt_iff,known_live hact i ξ ξ' (h.mono hi)]
  apply propext
  rcases k with _ | k
  · specialize h₁ 0 le_rfl
    omega
  · have := h₁ k (Nat.le_succ k)
    have := h₁ (k+1) le_rfl
    omega

theorem clock_fails (h : clock act K ξ < K) : ¬ act (clock act K ξ) ξ := by
  intro ha
  have h₁ : live act (clock act K ξ) ξ := by
    intro j hj
    rcases hj.eq_or_lt with rfl | hj
    · exact ha
    · exact (clock_lt_iff.mp hj).2 j le_rfl
  exact lt_irrefl _ (clock_lt_iff.mpr ⟨h,h₁⟩)

theorem clock_full : clock act K ξ = K ↔ ∀ k < K, live act k ξ := by
  constructor
  · intro h k hk
    exact (clock_lt_iff.mp (hk.trans_eq h.symm)).2
  · intro h
    refine le_antisymm clock_le (not_lt.mp fun hk => ?_)
    exact clock_fails hk (h _ hk _ le_rfl)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ladder.Walk μ K}

/-- The stopped law for all the conditions together. -/
def stop (T : Ladder.Walk μ K) (act : ℕ → Record K → Prop) (hact : ∀ j, Known j (act j))
    (hs : ∀ ξ (k : Fin K), live act k ξ → |T.drift k ξ| ≤ 1/2)
    (h0 : ∀ ξ, T.mass 0 ξ ≠ 0) : Ladder.Low.Stop T where
  time := clock act K
  le _ := clock_le
  known := known_less hact
  small ξ k hk := hs ξ k (clock_lt_iff.mp hk).2
  start := h0

/-- A variable determined by the record up to the stopping time. -/
def At {E : Type} (τ : Record K → ℕ) (X : Record K → E) : Prop :=
  ∀ k ξ ξ', τ ξ = k → Same k ξ ξ' → X ξ = X ξ'

theorem at_clock (hact : ∀ j, Known j (act j)) (l : ℕ) :
    At (clock act K) (clock act l) := by
  intro k ξ ξ' ht h
  by_cases hl : l ≤ K
  · rw [clock_eq_min hl,clock_eq_min hl,ht,show clock act K ξ' = k from
      Eq.mp (known_time hact K k ξ ξ' h) ht]
  · have hk : K ≤ k ∨ k < K := le_or_gt _ _
    rcases hk with hk | hk
    · rw [Report.same_top (h.mono hk)]
    · have h' : clock act K ξ' = k := Eq.mp (known_time hact K k ξ ξ' h) ht
      rw [clock_eq_min (not_le.mp hl).le] at ht h'
      omega

theorem at_halted {E : Type} (hact : ∀ j, Known j (act j)) {F : ℕ → Record K → E}
    (hF : ∀ j, Known j (F j)) {l : ℕ} (hl : l ≤ K) :
    At (clock act K) (Schatten.halted act F l) := by
  intro k ξ ξ' ht h
  have h₁ := at_clock hact l k ξ ξ' ht h
  rw [Schatten.halted,Schatten.halted,← h₁]
  apply hF
  apply h.mono
  rw [clock_eq_min hl,ht]
  exact min_le_right _ _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
