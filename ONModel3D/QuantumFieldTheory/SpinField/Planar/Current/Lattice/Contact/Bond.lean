module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Definition

/-!
# The lattice bound for one bond and any number of spins

This is S21 (3) at lattice sites. The current has exponent two and each
spin the same exponent γ. All positions are allowed to coincide.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact

open Critical Critical.Interaction Filter QFTInfra.Foundation
open Stress (position)

/-- Exponent two for the current and γ for each spin. -/
def exponent (γ : ℝ) (n : ℕ) : Fin (n + 1) → ℝ := Fin.cons 2 fun _ => γ

/-- S21 (3) in lattice form. All sites are allowed to coincide. The
constant depends on the word and on the size of the region. -/
def BondBound (ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (γ : ℝ) : Prop :=
  ∀ (n : ℕ) (i : Fin 3) (l : Fin n → Fin 2) (R : ℝ), ∃ C : ℝ, ∀ᶠ a : Spacing in atBot,
    ∀ p : Fin (n + 1) → Site, (∀ j, ‖position a (p j)‖ ≤ R) →
      |latticeCorrelation ν (observable z) a (Fin.cons (vector i) (spin ∘ l)) p| ≤
        C * coarse a.val (exponent γ n) (position a ∘ p)

/-- It suffices to use any lower bounds for the separations of the slots. -/
theorem BondBound.of_separation {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}
    {z : Spacing → Spacing} {γ : ℝ}
    (h : ∀ (n : ℕ) (i : Fin 3) (l : Fin n → Fin 2) (R : ℝ), ∃ C : ℝ, ∀ᶠ a : Spacing in atBot,
      ∀ (p : Fin (n + 1) → Site) (r : Fin (n + 1) → ℝ), (∀ j, ‖position a (p j)‖ ≤ R) →
        (∀ j, 0 ≤ r j ∧ r j ≤ 1) →
        (∀ j k, k ≠ j → r j ≤ ‖position a (p j) - position a (p k)‖) →
        |latticeCorrelation ν (observable z) a (Fin.cons (vector i) (spin ∘ l)) p| ≤
          C * ((a.val + r 0) ^ (-2 : ℝ) * ∏ k : Fin n, (a.val + r k.succ) ^ (-γ))) :
    BondBound ν z γ := by
  intro n i l R
  obtain ⟨C, hC⟩ := h n i l R
  refine ⟨C, hC.mono fun a ha p hp => ?_⟩
  refine (ha p (gap (position a ∘ p)) hp (fun j => ⟨gap_nonneg _ j, gap_le_one _ j⟩)
    fun j k hk => gap_le (position a ∘ p) hk).trans_eq ?_
  rw [coarse, Fin.prod_univ_succ]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact
end
