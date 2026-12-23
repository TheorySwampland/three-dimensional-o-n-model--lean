module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Definition

/-! Countably many properties of large boxes in one condition. At the scale v only the first v properties are demanded, and only where they hold for all large boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State

open Filter

/-- One condition for a sequence of properties of large boxes. -/
theorem Demand.collect (E : ℕ → Demand) : ∃ r : Demand, r.Ample ∧
    ∀ (n v : ℕ) (o : Site) (Λ : Finset Site), n ≤ v → r v o Λ →
      (∀ᶠ Ω : Finset Site in atTop, E n v o Ω) → E n v o Λ := by
  refine ⟨fun v o Λ => ∀ n ∈ Finset.range (v+1), (∀ᶠ Ω : Finset Site in atTop, E n v o Ω) → E n v o Λ,
    fun v o => (eventually_all_finset _).mpr fun n _ => ?_,
    fun n v o Λ hn hr => hr n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))⟩
  by_cases h : ∀ᶠ Ω : Finset Site in atTop, E n v o Ω
  · exact h.mono fun Λ hΛ _ => hΛ
  · exact .of_forall fun Λ hΛ => (h hΛ).elim

/-- Two conditions together. -/
theorem Demand.Ample.and {r s : Demand} (hr : r.Ample) (hs : s.Ample) :
    Demand.Ample fun v o Λ => r v o Λ ∧ s v o Λ := fun v o => (hr v o).and (hs v o)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State
end
