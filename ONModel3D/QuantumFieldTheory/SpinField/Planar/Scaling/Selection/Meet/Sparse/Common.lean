module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Exceptional
import Mathlib.Tactic.Linarith

/-! Two true path laws share one good set for their log-ratio comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse

open Real Filter Finset

variable {Ω : Type*} [DecidableEq Ω] {S H : Finset Ω} {p q P Q : Ω → ℝ}
    {δ η b D : ℝ}

/-- The shadow kernels can have a common zero on histories that are not
observed. True paths missing from this support are charged to variation. -/
def LocalRatio (P Q η : ℝ) : Prop :=
  P = 0 ∧ Q = 0 ∨ 0 < P ∧ 0 < Q ∧ |log (P/Q)| ≤ η

/-- Total variation, restricted to the chosen atoms, without the factor
one half. -/
def variation (S : Finset Ω) (p P : Ω → ℝ) := ∑ x ∈ S, |p x - P x|

/-- The discarded mass is bounded simultaneously in the two original
laws. A relative estimate for the original density is needed only where
the approximation test passes. -/
theorem common (hH : H ⊆ S)
    (hp : ∀ x ∈ S, 0 ≤ p x) (hq : ∀ x ∈ S, 0 ≤ q x)
    (hbad : ∑ x ∈ S \ H, (p x + q x) ≤ b)
    (hlocal : ∀ x ∈ H, LocalRatio (P x) (Q x) η)
    (hη : η ≤ 1/4) (hδ : 0 < δ) (hd : δ ≤ 1/16)
    (htv : variation S p P + variation S q Q ≤ δ * D) :
    ∃ g ⊆ H, (∑ x ∈ S \ g, (p x + q x) ≤ b + 6*D) ∧ ∀ x ∈ g,
      0 < p x ∧ 0 < q x ∧ |log (p x/q x) - log (P x/Q x)| ≤ 12 * δ ∧
      |p x/q x-1| ≤ 2*(η+12*δ) := by
  let E (x : Ω) := |p x - P x| + |q x - Q x|
  have hE (x : Ω) (_ : x ∈ S) : 0 ≤ E x := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsum : ∑ x ∈ H, E x ≤ δ * D := by
    unfold variation at htv
    rw [← sum_add_distrib] at htv
    exact (sum_le_sum_of_subset_of_nonneg hH fun x hx _ => hE x hx).trans htv
  have hQ (x : Ω) (hx : x ∈ H) : 0 ≤ Q x := by
    rcases hlocal x hx with h | h
    · exact h.2.ge
    exact h.2.1.le

  have hr (x : Ω) (hx : x ∈ H) : (p x + q x)/2 ≤ 2 * Q x + E x := by
    have hP : P x ≤ 2 * Q x := by
      rcases hlocal x hx with h | ⟨h₁, h₂, he⟩
      · rw [h.1, h.2, mul_zero]
      exact (compare_mass h₁ h₂ he hη).1
    have h₁ := hE x (hH hx)
    unfold E at h₁ ⊢
    linarith only [h₁, hQ x hx, hP, le_abs_self (p x - P x), le_abs_self (q x - Q x)]
  obtain ⟨g, hg, _, hmass, he⟩ := WordJet.trim hQ (fun x hx => hE x (hH hx)) hr hδ
    (by linarith only [hd]) hsum
  refine ⟨g, hg, ?_, ?_⟩
  · simp only [div_eq_mul_inv, ← sum_mul] at hmass
    rw [sum_sdiff_eq_sub (hg.trans hH)]
    rw [sum_sdiff_eq_sub hg] at hmass
    rw [sum_sdiff_eq_sub hH] at hbad
    linarith only [hmass, hbad]
  intro x hx
  obtain ⟨hqx, hex⟩ := he x hx
  have hxs := hH (hg hx)
  rcases hlocal x (hg hx) with h | h
  · exact (hqx.ne' h.2).elim
  exact relative (hp x hxs) (hq x hxs) h.1 hqx h.2.2 hη hδ.le hd hex

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse
