module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ArmLoss.Gap
import Mathlib.Tactic.Linarith

/-! The threshold for the near comparison affects only the first B+M
indices, measured by the increments of a capped index. The sum of those
increments telescopes even when the initial interval has no good shells. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ArmLoss

open Budget

variable {x b t : ℕ → ℝ} {δ C C₀ : ℝ} {B M i n u v : ℕ}

/-- The near estimate with its threshold fixed for a particular span. -/
def Near (x b t : ℕ → ℝ) (δ C : ℝ) (B M : ℕ) : Prop :=
  ∀ u v, B ≤ u → u < v → v ≤ u + M → Good x δ u → Good x δ v → b u - t v ≤ C

theorem Block.loss (h : Block x δ M i n u v) (hs : Step x b t δ C) (hc : 0 ≤ C)
    (hm : Near x b t δ C B M) (hn : Good x δ n) :
    b u - t n ≤ ((v : ℝ) - u) + 3 * C + ((min n (B + M) : ℕ) : ℝ) - min u (B + M) := by
  have hg := hs.far u v h.gap h.middle
  have hp := hs.compare v h.middle
  have hcap : ((min u (B + M) : ℕ) : ℝ) ≤ min n (B + M) :=
    Nat.cast_le.mpr (min_le_min_right _ (h.gap.le.trans h.upper))
  rcases h.upper.eq_or_lt with hv | hv
  · subst n
    linarith only [hcap, hg, hc]
  by_cases hb : B ≤ v
  · linarith only [hcap, hg, hp, hm v n hb hv h.close h.middle hn]
  · have hc₁ : min n (B + M) = n := min_eq_left (h.close.trans (by omega))
    have hc₂ : ((min u (B + M) : ℕ) : ℝ) ≤ v := Nat.cast_le.mpr ((min_le_left _ _).trans h.gap.le)
    rw [hc₁]
    linarith only [hc₂, hg, hp, hs.far v n hv hn]

/-- q counts blocks, J adds the lengths of the consecutive-shell gaps.
Each block has at most one extra near step. Step (3) can start at the
initial index i with no hypothesis on the shell there. -/
theorem telescope (hg : Growth x C₀) (hs : Step x b t δ C) (hδ : 0 ≤ δ)
    (hc : 0 ≤ C) (hm : Near x b t δ C B M) (hin : i < n) (hn : Good x δ n) :
    ∃ J q : ℕ, J ≤ n - i ∧ q * M ≤ n - i + M ∧
      b i - t n ≤ J + 4 * C * q + ((min n (B + M) : ℕ) : ℝ) - min i (B + M) ∧
      x n - x i + (2 - δ) * J ≤ 2 * ((n : ℝ) - i) + (2 + 2 * C₀) * q := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨u, v, h⟩ := exists_block hn hin M
    have hl := h.loss hs hc hm hn
    have hx := h.growth hg hδ
    have huv := h.gap
    have hvn := h.upper
    rcases h.lower.eq_or_lt with hi | hi
    · subst u
      refine ⟨v - i, 1, by omega, by rw [one_mul]; omega, ?_, ?_⟩
      · rw [Nat.cast_sub huv.le, Nat.cast_one, mul_one]
        linarith only [hl, hc]
      · rwa [Nat.cast_sub huv.le, Nat.cast_one, mul_one]
    have hu := h.left.resolve_left hi.ne'
    have hlong := h.advance.resolve_left hi.ne'
    obtain ⟨J, q, hJ, hq, hb, hxi⟩ := ih u (by omega) hi hu
    refine ⟨J + (v - u), q + 1, by omega, ?_, ?_, ?_⟩
    · rw [Nat.succ_mul]
      omega
    · rw [Nat.cast_add, Nat.cast_sub huv.le, Nat.cast_add, Nat.cast_one]
      linarith only [hb, hl, hs.compare u hu]
    · rw [Nat.cast_add, Nat.cast_sub huv.le, Nat.cast_add, Nat.cast_one]
      linarith only [hxi, hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ArmLoss
