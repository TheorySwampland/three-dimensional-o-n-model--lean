module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Variation
import Mathlib.Tactic.Linarith

/-! The relative estimate after taking a marginal or a common randomization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse

open Real Filter Finset

open WordJet
open scoped Classical

/-- Restore the pointwise form after forgetting records. No global
moment of the true density ratio is required. -/
theorem reweight (P : Pair) (Z : P.Ω → ℝ) {δ τ η : ℝ} {d : ℕ} (hd : 0 < d)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (he : variation P.atoms P.p (fun x => P.q x * Z x) +
      (∑ x ∈ P.atoms, P.q x * |Z x - 1| ^ d) / τ ^ d ≤ δ * η) :
    ∃ g ⊆ P.atoms, (∑ x ∈ P.atoms \ g, (P.p x + P.q x) ≤ 4 * η) ∧
      ∀ x ∈ g, 0 < P.q x ∧ |P.p x / P.q x - Z x| ≤ δ ∧ |P.p x / P.q x - 1| ≤ δ + τ := by
  let E (x : P.Ω) := |P.p x - P.q x * Z x| + P.q x * (|Z x - 1| / τ) ^ d
  have hh (x : P.Ω) (hx : x ∈ P.atoms) :
      0 ≤ P.q x * (|Z x - 1| / τ) ^ d :=
    mul_nonneg (P.right x hx) (pow_nonneg (div_nonneg (abs_nonneg _) hτ.le) _)
  have hc (x : P.Ω) (hx : x ∈ P.atoms) : P.p x ≤ 2 * P.q x + E x := by
    have hb : |Z x - 1| ≤ |Z x - 1| / τ :=
      (le_div_iff₀ hτ).mpr (mul_le_of_le_one_right (abs_nonneg _) hτ')
    exact cover_mass (P.right x hx) hb hd
  have ht : ∑ x ∈ P.atoms, E x ≤ δ * η := by
    simpa only [E, sum_add_distrib, mul_pow, div_eq_mul_inv, ← mul_assoc, ← sum_mul, inv_pow,
      variation] using he

  obtain ⟨g, hg, hq, hp, hr⟩ := trim P.right
    (fun x hx => add_nonneg (abs_nonneg _) (hh x hx)) hc hδ hδ' ht
  refine ⟨g, hg, ?_, ?_⟩
  · rw [sum_add_distrib]
    linarith only [hp, hq]
  intro x hx
  obtain ⟨h, hb⟩ := hr x hx
  have h₁ := (le_add_of_nonneg_right (hh x (hg hx))).trans hb
  have h₂ := (le_add_of_nonneg_left (abs_nonneg _)).trans hb
  have hz : |P.p x / P.q x - Z x| ≤ δ := by
    rw [div_sub' h.ne', abs_div, abs_of_pos h, div_le_iff₀ h]
    exact h₁
  have hu : (|Z x - 1| / τ) ^ d ≤ 1 := by
    apply le_of_mul_le_mul_left _ h
    rw [mul_one]
    exact h₂.trans (mul_le_of_le_one_left h.le hδ')
  have hv : |Z x - 1| ≤ τ := by
    by_contra! hf
    exact (one_lt_pow₀ ((one_lt_div hτ).mpr hf) hd.ne').not_ge hu
  exact ⟨h, hz, (abs_sub_le _ (Z x) _).trans (add_le_add hz hv)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse
