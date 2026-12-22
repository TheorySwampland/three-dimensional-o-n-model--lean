module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Cover the configurations of four windows with an intersecting pair
by the six choices of that pair. Symmetry reduces the upper bound to
the contribution from the first two slots. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact

variable {α : Type*}

private def total (s : Finset α) (A : α → α → α → α → ℝ) : ℝ :=
  ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, A a b c d

private theorem total_left (s : Finset α) (A : α → α → α → α → ℝ) :
    total s (fun a b c d => A b a c d) = total s A :=
  Finset.sum_comm

private theorem total_middle (s : Finset α) (A : α → α → α → α → ℝ) :
    total s (fun a b c d => A a c b d) = total s A :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem total_right (s : Finset α) (A : α → α → α → α → ℝ) :
    total s (fun a b c d => A a b d c) = total s A :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem cover_le (s : Finset α) (R : α → α → Prop) [DecidableRel R]
    (A : α → α → α → α → ℝ)
    (hn : ∀ a b c d, 0 ≤ A a b c d)
    (h₁ : ∀ a b c d, A a b c d = A b a c d)
    (h₂ : ∀ a b c d, A a b c d = A a c b d)
    (h₃ : ∀ a b c d, A a b c d = A a b d c)
    (hz : ∀ a b c d, ¬ R a b → ¬ R a c → ¬ R a d → ¬ R b c → ¬ R b d → ¬ R c d →
      A a b c d = 0) :
    (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, A a b c d) ≤
      6 * ∑ a ∈ s, ∑ b ∈ s with R a b, ∑ c ∈ s, ∑ d ∈ s, A a b c d := by
  let P (a b c d : α) := if R a b then A a b c d else 0
  have hp (a b c d : α) : 0 ≤ P a b c d := by
    unfold P
    split
    · exact hn _ _ _ _
    · exact le_rfl
  have hb (a b c d : α) :
      A a b c d ≤ P a b c d + P a c b d + P a d b c +
        P b c a d + P b d a c + P c d a b := by
    have h₁₂ := hp a b c d
    have h₁₃ := hp a c b d
    have h₁₄ := hp a d b c
    have h₂₃ := hp b c a d
    have h₂₄ := hp b d a c
    have h₃₄ := hp c d a b
    by_cases hab : R a b
    · have he : A a b c d = P a b c d := (ite_eq_left hab).symm
      linarith
    by_cases hac : R a c
    · have he : A a b c d = P a c b d := (h₂ a b c d).trans (ite_eq_left hac).symm
      linarith
    by_cases had : R a d
    · have he : A a b c d = P a d b c :=
        (h₃ a b c d).trans ((h₂ a b d c).trans (ite_eq_left had).symm)
      linarith
    by_cases hbc : R b c
    · have he : A a b c d = P b c a d :=
        (h₁ a b c d).trans ((h₂ b a c d).trans (ite_eq_left hbc).symm)
      linarith
    by_cases hbd : R b d
    · have he : A a b c d = P b d a c :=
        (h₁ a b c d).trans ((h₃ b a c d).trans ((h₂ b a d c).trans (ite_eq_left hbd).symm))
      linarith
    by_cases hcd : R c d
    · have he : A a b c d = P c d a b :=
        (h₂ a b c d).trans ((h₁ a c b d).trans ((h₃ c a b d).trans
          ((h₂ c a d b).trans (ite_eq_left hcd).symm)))
      linarith
    rw [hz a b c d hab hac had hbc hbd hcd]
    linarith
  have hsum : (∑ a ∈ s, ∑ b ∈ s with R a b, ∑ c ∈ s, ∑ d ∈ s, A a b c d) =
      total s P := by
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : R a b <;> simp [P,h]
  have h₁₃ := total_middle s P
  have h₁₄ := (total_right s (fun a b c d => P a c b d)).trans h₁₃
  have h₂₃ := (total_left s (fun a b c d => P a c b d)).trans h₁₃
  have h₂₄ := (total_left s (fun a b c d => P a d b c)).trans h₁₄
  have h₃₄ := (total_middle s (fun a b c d => P b d a c)).trans h₂₄
  rw [hsum]
  refine le_trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => hb a b c d) ?_
  simp only [Finset.sum_add_distrib]
  change total s P + total s (fun a b c d => P a c b d) + total s (fun a b c d => P a d b c) +
    total s (fun a b c d => P b c a d) + total s (fun a b c d => P b d a c) +
    total s (fun a b c d => P c d a b) ≤ _
  rw [h₁₃,h₁₄,h₂₃,h₂₄,h₃₄]
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact
