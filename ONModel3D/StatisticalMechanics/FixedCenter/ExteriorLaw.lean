module

public import ONModel3D.StatisticalMechanics.FixedCenter.Restriction
public import ONModel3D.StatisticalMechanics.FixedCenter.AxisBoundary

/-! The comparison tests in center-plane/twoblock.md, lines 34–41,
depend only on the prescribed window. Translating that window and all
letters together leaves the aligned reading unchanged. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

variable {N : ℕ+} {i j : Fin N} {A : Finset (Fin N)} (D : Radial.Split A i j)

theorem integral_test_fill_eq (t : ℝ) (p q : Letters Site) (Ω : Finset Site)
    (hp : support p ⊆ Ω) (hq : support q ⊆ Ω) (β : ℝ) (b : Site → SpinSpace N)
    (σ τ : SpinConfiguration N) :
    (∫ s, test D t p q s ∂(volumeLaw β Ω b σ).toMeasure) =
      ∫ s, test D t p q s ∂(volumeLaw β Ω b τ).toMeasure := by
  let F : C(SpinConfiguration N, ℝ) := ⟨test D t p q, continuous_test D t p q⟩
  refine (integral_volumeLaw β Ω b σ F).trans (Eq.trans ?_ (integral_volumeLaw β Ω b τ F).symm)
  apply congrArg (finiteExpectation β Ω b)
  funext η
  exact (test_fill D t p q Ω hp hq σ η).trans (test_fill D t p q Ω hp hq τ η).symm

theorem support_moveLetters (a : Site) (p : Letters Site) :
    support (moveLetters a p) = move a (support p) := by
  rw [support, moveLetters, List.map_map, move, support, Finset.map_eq_image,
    ← List.toFinset_map, List.map_map]
  rfl

theorem test_subset_move (a : Site) {p : Letters Site} {Λ : Finset Site}
    (hp : support p ⊆ Λ) : support (moveLetters a p) ⊆ move a Λ := by
  rw [support_moveLetters, move, move, Finset.map_subset_map]
  exact hp

theorem integral_aligned_move (t : ℝ) (p q : Letters Site) (β : ℝ) (k : Fin N)
    (a : Site) (Λ : Finset Site) :
    (∫ s, test D t (moveLetters a p) (moveLetters a q) s
      ∂(aligned β k (move a Λ)).toMeasure) =
      ∫ s, test D t p q s ∂(aligned β k Λ).toMeasure := by
  rw [← translate_aligned β k a Λ, integral_translate _ _ (continuous_test D t p q)]
  simp only [test_shift]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
end
