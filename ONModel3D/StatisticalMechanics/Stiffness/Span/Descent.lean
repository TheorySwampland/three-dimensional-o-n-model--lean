module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Fork
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The logarithmic costs of the heights along a ray. The height at a site is
large if the height at a neighbour is large and the own amplitude is not small,
so the costs of all bonds of the ray are bounded by the costs of the amplitudes
on it and of the heights at its far end, continuity/span.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open Directional (adjacent)

variable {c β q : ℝ} {A B X Y t x y : Site → ℝ} {v u w : Site} {d : Fin 3 × Bool} {k k' m L : ℕ}

/-- The cost X of a height at a site is at most the cost of a height at a
neighbour, twice the cost A of the own amplitude and a constant. -/
structure Falls (c : ℝ) (A X : Site → ℝ) : Prop where
  amplitude : ∀ z, 0 ≤ A z
  height : ∀ z, 0 ≤ X z
  step : ∀ z, ∀ w ∈ adjacent z, X z ≤ 2 * A z + X w + c

theorem next_eq (v : Site) (k : ℕ) (d : Fin 3 × Bool) :
    v + (k + 1) • step d = v + k • step d + step d := by rw [succ_nsmul, add_assoc]

theorem Falls.along (h : Falls c A X) (hc : 0 ≤ c) (v : Site) (d : Fin 3 × Bool) (hk : k ≤ m) :
    X (v + k • Span.step d) ≤
      2 * ∑ j ∈ Finset.Ico k m, A (v + j • Span.step d) + X (v + m • Span.step d) + m * c := by
  induction m, hk using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.sum_empty]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hc]
  | succ m hm ih =>
    have h1 := h.step (v + m • Span.step d) (v + (m + 1) • Span.step d) (by
      rw [next_eq]
      exact step_adjacent _ d)
    rw [Finset.sum_Ico_succ_top hm]
    push_cast
    linarith only [ih, h1]

/-- The part of a ray between two sites beyond its start. -/
theorem Falls.beyond (h : Falls c A X) (hc : 0 ≤ c) (v : Site) (d : Fin 3 × Bool) (h1 : 1 ≤ k)
    (hk : k ≤ m) (hm : m ≤ L) :
    X (v + k • Span.step d) ≤ 2 * toll A L v d + X (v + m • Span.step d) + m * c := by
  have h2 : ∑ j ∈ Finset.Ico k m, A (v + j • Span.step d) ≤ toll A L v d :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
      have := Finset.mem_Ico.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩) fun j _ _ => h.amplitude _
  linarith only [h.along hc v d hk, h2]

theorem toll_add (A B : Site → ℝ) (L : ℕ) (v : Site) (d : Fin 3 × Bool) :
    toll (fun z => A z + B z) L v d = toll A L v d + toll B L v d := Finset.sum_add_distrib

/-- Heights of different colours at two sites of a ray beyond its start. -/
theorem beyond_pair (h : Falls c A X) (h' : Falls c B Y) (hc : 0 ≤ c) (h1 : 1 ≤ k) (hk : k ≤ m)
    (h1' : 1 ≤ k') (hk' : k' ≤ m) (hm : m ≤ L)
    (hq : X (v + m • step d) + Y (v + m • step d) ≤ q) :
    X (v + k • step d) + Y (v + k' • step d) ≤
      2 * toll (fun z => A z + B z) L v d + q + 2 * m * c := by
  rw [toll_add]
  linarith only [h.beyond hc v d h1 hk hm, h'.beyond hc v d h1' hk' hm, hq]

/-- At every bond of a ray one height of each colour is cheap. -/
theorem bond_pair (h : Falls c A X) (h' : Falls c B Y) (hc : 0 ≤ c) (hk : k < m) (hm : m ≤ L)
    (hq : X (v + m • step d) + Y (v + m • step d) ≤ q) :
    X (v + k • step d) + Y (v + (k + 1) • step d) ≤
        A v + B v + 2 * toll (fun z => A z + B z) L v d + q + (2 * m + 1) * c ∨
      X (v + (k + 1) • step d) + Y (v + k • step d) ≤
        A v + B v + 2 * toll (fun z => A z + B z) L v d + q + (2 * m + 1) * c := by
  have ha := h.amplitude v
  have hb := h'.amplitude v
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · have h1 := beyond_pair h h' hc le_rfl (by omega : 1 ≤ m) le_rfl (by omega : 1 ≤ m) hm hq
    have h2 := h.step v (v + (0 + 1) • step d) (by simpa using step_adjacent v d)
    have h3 := h'.step v (v + (0 + 1) • step d) (by simpa using step_adjacent v d)
    simp only [zero_add] at h1 h2 h3 ⊢
    rw [zero_smul, add_zero]
    rcases le_total (A v) (B v) with h4 | h4
    · exact .inl (by linarith only [h1, h2, h4])
    · exact .inr (by linarith only [h1, h3, h4])
  · have h1 := beyond_pair h h' hc h0 hk.le (by omega : 1 ≤ k + 1) hk hm hq
    exact .inl (by linarith only [h1, ha, hb, hc])

/-- A cheap pair of heights gives a large conductance. -/
theorem conduct_ge (hβ : 0 ≤ β) (hx : ∀ z, 0 < x z) (hy : ∀ z, 0 < y z)
    (h : -Real.log (x u) + -Real.log (y w) ≤ q ∨ -Real.log (x w) + -Real.log (y u) ≤ q) :
    β * Real.exp (-q) ≤ conduct β x y u w := by
  have key {z z' : Site} (h : -Real.log (x z) + -Real.log (y z') ≤ q) :
      Real.exp (-q) ≤ y z' * x z := by
    rw [← Real.exp_log (hx z), ← Real.exp_log (hy z'), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [h])
  refine mul_le_mul_of_nonneg_left ?_ hβ
  rcases h with h | h
  · linarith only [key h, mul_nonneg (hy u).le (hx w).le]
  · linarith only [key h, mul_nonneg (hy w).le (hx u).le]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
