module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Quote.Entry

/-! The quadratic signal variance for a fixed sample is bounded by
the full sum of its pair payments. No averaging over samples is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Quote

open MeasureTheory Finset Moderate Cost
open Chance (selected source)
open scoped ContDiff

variable {T : Type} [Fintype T] [DecidableEq T] {N : ℕ+} {a b c d : Fin N}
  {H : Space N T → ℝ} {h t κ : ℝ} {r : T → Bool}

theorem variance {hab : a ≠ b} (hH : Continuous H) (ht : 0 < t) (hκ : 0 < κ)
    (hd : Diag hab H c h) (hp : Pair hab H c d h) {q : Family r}
    (g : Control hab H c d h t κ r q)
    (hA : ∀ i x, x i * coef H b c h t r i x =
      -(∑ j, Elliptic.D j (cross H b c d h t r i j) x) - Elliptic.D i (coef H b c h t r i) x) :
    (∫ σ, (squareSum c (selected r) σ - ∫ τ, squareSum c (selected r) τ ∂Record.law H)^2
      ∂Record.law H) ≤
      32 * (1 + 1/κ) * ∑ i ∈ selected r, ∑ j ∈ selected r, payment hab H c d h t r i j := by
  have := Record.law_probability hH
  have hy := continuous_signal (T := T) c
  have := Noise.probability (selected r) (Record.law H) hy
  have he := g.entries hH ht hκ hd hp
  refine (Noise.variance_le (selected r) (Record.law H) hy).trans ?_
  rw [← sum_charge]
  exact Divergence.variance_le (A := coef H b c h t r) (H := cross H b c d h t r)
    (R := charge hab H c d h t κ r)
    (Noise.hasDensity (selected r) (Record.law H) hy)
    (Weak.A_c1 _ _ _ _ _ _) g.ha' (coef_bound hH b c h t r)
    (Noise.memLp_obs _ _ hy) g.hq (fun i j => (he i j).pos)
    (Weak.Hstar_c1 _ _ _ _ _ _ _)
    (fun i j => (he i j).integrable) (fun i j => (he i j).nonneg)
    (fun i j => (he i j).square) hA g.hL

theorem input [AddCommGroup T] (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (β : ℝ) (p : Site →+ T) (s h : ℝ)
    (ht : 0 < t) (hκ : 0 < κ)
    (hd : Diag hab (pendantAction β p a b s h) c h)
    (hp : Pair hab (pendantAction β p a b s h) c d h)
    (hctrl : ∀ r, ∃ q, Control hab (pendantAction β p a b s h) c d h t κ r q) :
    Cost.Input hab (pendantAction β p a b s h) c d h t (32 * (1 + 1/κ)) := by
  refine ⟨hd, hp, ?_⟩
  intro r
  obtain ⟨q, g⟩ := hctrl r
  exact variance (Anisotropy.continuous_pendantAction β p a b s h) ht hκ hd hp g
    (Weak.identity hac had hbc hbd hcd β p s h _ _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Quote
end
