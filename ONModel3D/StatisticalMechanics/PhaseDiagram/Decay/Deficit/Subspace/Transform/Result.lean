module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Transform.Area
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Transform.Slot

/-! The three estimates used for deterministic correction terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory Table.Partition Terminal

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {A ε b c : ℝ} {R r k n : ℕ} {p : ℤ} {M : Mesh A R r p ε}
    {S : Finset Site} {T : Finset (Fin n)}

namespace Basis

variable (P : Basis M k b)

/-- At high order it is enough to contract the original table, masked to
the ordinary slots, and use the triangle inequality. -/
theorem correction_high (hS : M.whole ⊆ S) (hc : Covers A R r p T S) (hn : 2 ≤ n)
    (E : (SpinConfiguration N → ℝ) → ℝ) {F : (Fin n → ↥S) → ℝ}
    (he : ∀ y, (∀ e ∉ T, (y e).val ∈ M.whole) → zero i j ν R S y = F y)
    (hF : size F ≤ c) :
    area A R r p T (correction (state ν.toMeasure) E (signalAt i j ν R)
      (P.projected (signalAt i j ν R)) T) ≤ 2*c := by
  rw [two_mul]
  exact (P.correction_le hS hc hn E F he).trans ((Action.size_sub _ _).trans
    (add_le_add ((Action.pass_size (P.complement_bound hS) _ F).trans hF) hF))

/-- At low order retain the projection in one of the differing slots. -/
theorem correction_low (hS : M.whole ⊆ S) (hc : Covers A R r p T S) (hn : 2 ≤ n)
    (E : (SpinConfiguration N → ℝ) → ℝ) (h₀ : 0 ≤ c)
    (h : ∀ a : Fin n, size (act (Action.changeAt (P.matrix S) a) (zero i j ν R S)) ≤ c) :
    area A R r p T (correction (state ν.toMeasure) E (signalAt i j ν R)
      (P.projected (signalAt i j ν R)) T) ≤ n*c := by
  refine (P.correction_le hS hc hn E (zero i j ν R S) (fun _ _ => rfl)).trans
    ((Action.difference (P.complement_bound hS) Tᶜ _ h).trans ?_)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_univ Tᶜ).trans (Fintype.card_fin _).le)) h₀

/-- The coarse rank controls the size of an individual projected slot. -/
theorem correction_rank (hS : M.whole ⊆ S) (hc : Covers A R r p T S) (hn : 2 ≤ n)
    (E : (SpinConfiguration N → ℝ) → ℝ)
    (h : ∀ a : Fin n, Bound (Tensor.slot a (zero i j ν R S)) c) :
    area A R r p T (correction (state ν.toMeasure) E (signalAt i j ν R)
      (P.projected (signalAt i j ν R)) T) ≤ n*(c * Real.sqrt (Fintype.card P.Index)) := by
  refine P.correction_low hS hc hn E
    (mul_nonneg (h ⟨0, by omega⟩).1 (Real.sqrt_nonneg _)) fun a => ?_
  rw [← P.matrix_size hS]
  exact Action.change_size _ (h a)

end Basis

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
