module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Quote.Rate

/-! The diagonal and off-diagonal entries have distinct denominators.
Both enter the same integrated Cauchy inequality, with their original
densities included. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Quote

open MeasureTheory Finset Moderate Cost
open Chance (selected source)
open scoped ContDiff

variable {T : Type} [Fintype T] [DecidableEq T] {N : ℕ+} {a b c d : Fin N}
  {H : Space N T → ℝ} {h t κ : ℝ} {r : T → Bool}

structure Entry {S : Finset T} (q F R : (S → ℝ) → ℝ) : Prop where
  pos : ∀ x, 0 ≤ q x
  integrable : Integrable R
  nonneg : ∀ x, 0 ≤ R x
  square : ∀ x, (F x)^2 ≤ R x * q x

namespace Control

variable {hab : a ≠ b} {q : Family r} (g : Control hab H c d h t κ r q)
include g

theorem diagonal (hH : Continuous H) (ht : 0 < t) (hκ : 0 < κ)
    (hd : Diag hab H c h) (i : selected r) :
    Entry (q i i) (fun x => cross H b c d h t r i i x + coef H b c h t r i x)
      (charge hab H c d h t κ r i i) := by
  have := Record.law_probability hH
  have z := hd i
  have hb := Price.mix_nonneg (selected r) (Record.law H) (signal c) z.posB
  have hy : ∀ x, 0 ≤ Price.mix (selected r) (Record.law H) (signal c)
      (Price.raw h t (diagTest b i) r) x := by
    rw [raw_diag]
    exact fun x => (g.ha' i x).le
  have hi := Price.integrable_integrand z.signal z.unit ht z.contB z.posB
    (Price.continuous_raw z.cont h t r) hy i i
  have hn := Price.integrand_nonneg ht z.posB hy i i
  unfold charge rate
  simp only [ite_true]
  refine ⟨fun x => (hb x).trans (g.diag i x).2.2.1, hi.const_mul _,
    fun x => mul_nonneg (factor_pos hκ).le (hn x), ?_⟩
  intro x
  obtain ⟨hn, hle, hbq, htq⟩ := g.diag i x
  rw [Price.integrand, raw_diag]
  exact diagonal_le ht hκ (hb x) hn hle _ hbq htq
theorem off_diagonal (hH : Continuous H) (ht : 0 < t) (hκ : 0 < κ)
    (hp : Pair hab H c d h) {i j : selected r} (hne : i ≠ j) :
    Entry (q i j) (cross H b c d h t r i j) (charge hab H c d h t κ r i j) := by
  have := Record.law_probability hH
  have z := hp i j (fun e => hne (Subtype.ext e))
  have hb := Price.mix_nonneg (selected r) (Record.law H) (signal c) z.posB
  have hy : ∀ x, 0 ≤ Price.mix (selected r) (Record.law H) (signal c)
      (Price.raw h t (pairTest b d i j) r) x := by
    rw [raw_pair]
    exact fun x => (g.pair i j hne x).1
  have hi := Price.integrable_integrand z.signal z.unit ht z.contB z.posB
    (Price.continuous_raw z.cont h t r) hy i j
  have hn := Price.integrand_nonneg ht z.posB hy i j
  unfold charge rate
  simp only [ite_eq_right hne]
  refine ⟨fun x => (hb x).trans (g.pair i j hne x).2.1, hi.const_mul _,
    fun x => mul_nonneg (factor_pos hκ).le (hn x), ?_⟩
  intro x
  obtain ⟨hn, hbq, htq⟩ := g.pair i j hne x
  rw [Price.integrand, raw_pair]
  exact pair_le ht hκ (hb x) hn _ _ hbq htq

theorem entries (hH : Continuous H) (ht : 0 < t) (hκ : 0 < κ)
    (hd : Diag hab H c h) (hp : Pair hab H c d h) (i j : selected r) :
    Entry (q i j) (fun x => cross H b c d h t r i j x + (if i = j then coef H b c h t r i x else 0))
      (charge hab H c d h t κ r i j) := by
  by_cases hne : i = j
  · subst j
    simp only [ite_true]
    exact g.diagonal hH ht hκ hd i
  simp only [ite_eq_right hne, add_zero]
  exact g.off_diagonal hH ht hκ hp hne

end Control

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Quote
end
