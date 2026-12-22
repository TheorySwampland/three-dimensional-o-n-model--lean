module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short.Move

/-! Combine the finite graph moment inequalities with the actual
angular count. No positive lower bound for the total mass of
the current cell is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short

open Filter MeasureTheory Budget Experiment Bridge
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {loc : I → Site} {s : Segment} {T S Y : Finset I}
    {K A δ r η : ℝ} {k₀ k J N : ℕ} {l L M : List Segment} {ω : Table}
    {g : Bridge.Graph I E} {q : I → ℝ} {a : I} {m c C ρ : ℝ} {X : ℕ → ℝ}

def angularCost (K A : ℝ) (k₀ : ℕ) :=
  Normal.rate 2 1 1 (2*A) (2*K) * (k₀:ℝ)^4 * ((2:ℝ)^k₀)^2

def secondMass (g : Bridge.Graph I E) (q : I → ℝ) (a : I) (T Y : Finset I) (m : ℝ) :=
  ∑ b ∈ T, Marked.total g q a b (fun p => ENNReal.ofReal (Marked.unitTime Y m p ^ 2))

theorem loss (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hk₀ : 0 < k₀) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (hs : s.long = false) (hA : 0 ≤ A) (hK : 0 ≤ K) (hKr : K*(2:ℝ)^s.u ≤ 2^s.v)
    {d : Site} (hp : ∀ i ∈ T, tile s.v (loc i) = d) (hT : T.Nonempty)
    (hq : 0 ≤ q) (hu : q ≤ 1) (hm : 0 < m) (hρ : 0 ≤ ρ) (hc : 0 < c) (hC : 0 < C)
    (hl : reserve r s ≤ 1/2)
    (hy : ∀ y ∈ Y, q y = 1)
    (hfront : ∀ i ∈ T, ∀ u y, y ∈ Y → ¬good loc A δ k₀ k (L ++ s::M) s ω i u y)
    (hmove : ∀ i ∈ T, ∀ u j, hit loc K s i j → ∀ q', 0 ≤ q' → q' ≤ q →
      (∀ z, hit loc K s i z ∨ ¬good loc A δ k₀ k (L ++ s::M) s ω i u z → q' z = q z) →
        Trial.markMass g q' j (groupOf loc s T i) Y / m ≤ ρ * ∑ b ∈ S, response g q' j b)
    (h₁ : c * (∑ b ∈ T, response g q a b) ≤ Trial.markMass g q a T Y / m)
    (h₂ : secondMass g q a T Y m ≤ ENNReal.ofReal C * ∑ b ∈ T, ENNReal.ofReal (response g q a b))
    (hsmall : ρ * angularCost K A k₀ * (∑ b ∈ S, response g q a b) ≤
      c/2 * ∑ b ∈ T, response g q a b) :
    row g q a T (chance loc K A δ r k₀ k (L ++ s::M) s ω) ≤
      ENNReal.ofReal ((2:ℝ)^(-Trial.cost c C)) * row g q a T 1 := by
  obtain ⟨P⟩ := children loc s hT
  let σ := P.event K A δ k₀ k (L ++ s::M) ω
  let Z := Marked.unitTime Y m
  let f := fun p => ENNReal.ofReal (Z p)
  let f₂ := fun p => ENNReal.ofReal (Z p ^ 2)
  let u := fun z : I × List I => P.index z.1
  have hb : Trial.WordEstimate (Marked.words g q a T 1) (Marked.words g q a T f)
      (Marked.words g q a T f₂) (fun z => Normal.law (σ (u z) z)) c C := by
    refine Trial.WordEstimate.of_transfer (r := ENNReal.ofReal ρ) (L := ENNReal.ofReal
      (angularCost K A k₀)) (B := Marked.words g q a S 1) u (fun _ _ => P.measurable ..)
        (fun d => Eventually.of_forall fun t => move P hq hu hm hρ d t
          (fun y he => ⟨hy y he,hfront _ (P.sub d.property) t y he⟩)
          (hmove _ (P.sub d.property) t))
        (fun w _ => P.sum_bound hL hk₀ hk hδ hsm hs hA hK hKr hp ω w)
        ?_ ?_ (Marked.word_square g q a T (Marked.measurable_unitTime Y m) hc.le hC.le) ?_ ?_
    · have hg := Normal.rate_pos (by norm_num : (0:ℝ) ≤ 2) zero_lt_one zero_le_one
        (by positivity : 0 ≤ 2*A) (by positivity : 0 ≤ 2*K)
      have ha : 0 ≤ angularCost K A k₀ := by unfold angularCost; positivity
      rw [Marked.ordinary_sum g q a S hq,Marked.ordinary_sum g q a T hq,
        ← ENNReal.ofReal_mul hρ,← ENNReal.ofReal_mul (mul_nonneg hρ ha),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hsmall
    · rw [Marked.ordinary_sum g q a T hq]
      exact ENNReal.ofReal_ne_top
    · rw [Marked.ordinary_sum g q a T hq,← ENNReal.ofReal_mul hc.le,Marked.sum_words]
      exact (ENNReal.ofReal_le_ofReal h₁).trans_eq (Marked.row_first g hq hu a T hy hm).symm
    · rw [Marked.sum_words,Marked.ordinary_sum g q a T hq,
        ENNReal.ofReal_sum_of_nonneg (fun b _ => response_nonneg g q a b)]
      exact h₂
  have he := hb.retained hc hC (reserve_pos r s).le hl
  rw [Marked.weighted_words,Marked.ordinary_sum g q a T hq] at he
  rw [Marked.row_one g q a T hq]
  refine le_trans (le_of_eq ?_) he
  refine Finset.sum_congr rfl fun b hb => tsum_congr fun w => ?_
  simp only [chance,Trial.keepChance,σ,u,P.same_event ((hL.valid s (by simp)).lt hk₀ hk).le hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short
end
