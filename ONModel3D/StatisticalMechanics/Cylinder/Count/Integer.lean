module

public import ONModel3D.StatisticalMechanics.Cylinder.Count.Indicator
public import ONModel3D.StatisticalMechanics.Cylinder.Count.Approximation

/-! Finitely many moments at sufficiently high accuracy force equality of integer window counts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count

open Set

variable {ι κ : Type} {B M : ℝ}
variable {s : Series ι} {t : Series κ} {f g : ℝ → ℝ} {ε δ : ℝ}
variable {a b : ℝ} {n l : ℕ}

theorem integer_eq (h : |(n : ℝ) - l| < 1) : n = l := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  apply Nat.le_antisymm
  · apply Nat.lt_succ_iff.mp
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_succ]
    linarith
  apply Nat.lt_succ_iff.mp
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_succ]
  linarith

theorem Tests.integer (h : Tests a b δ f g) (hs : s.Control B M) (ht : t.Control B M)
    (hn : s.Counts a b n) (hl : t.Counts a b l)
    (he : ∀ i, δ ≤ |t.x i - a| ∧ δ ≤ |t.x i - b|)
    (hf : |s.test f - t.test f| < 1) (hg : |s.test g - t.test g| < 1) : n = l := by
  obtain ⟨h₁,h₂⟩ := h.squeeze hs hn
  obtain ⟨h₃,h₄⟩ := h.equal ht hl he
  rw [h₃] at hf
  rw [h₄] at hg
  exact integer_eq (abs_lt.mpr
    ⟨(abs_lt.mp hf).1.trans_le (sub_le_sub_right h₁ _),
      (sub_le_sub_right h₂ _).trans_lt (abs_lt.mp hg).2⟩)

theorem determine (B : ℝ) (hM : 0 < M) (ha : 0 < a) (hδ : 0 < δ) (hd : δ < a) (b : ℝ) :
    ∃ K : ℕ, ∃ η : ℝ, 0 < η ∧
      ∀ {ι κ : Type} {s : Series ι} {t : Series κ} {n l : ℕ},
        s.Control B M → t.Control B M → s.Counts a b n → t.Counts a b l →
        (∀ i, δ ≤ |t.x i - a| ∧ δ ≤ |t.x i - b|) →
        (∀ k ≤ K, |s.moment k - t.moment k| ≤ η) → n = l := by
  obtain ⟨f,g,h⟩ := tests ha hδ hd b
  obtain ⟨K,η,hη,hf⟩ := approximate B hM zero_lt_one h.left
  obtain ⟨J,τ,hτ,hg⟩ := approximate B hM zero_lt_one h.right
  refine ⟨max K J, min η τ, lt_min hη hτ, ?_⟩
  intro ι κ s t n l hs ht hn hl he hm
  refine h.integer hs ht hn hl he (hf hs ht ?_) (hg hs ht ?_)
  · exact fun k hk => (hm k (hk.trans (le_max_left _ _))).trans (min_le_left _ _)
  exact fun k hk => (hm k (hk.trans (le_max_right _ _))).trans (min_le_right _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count
end
