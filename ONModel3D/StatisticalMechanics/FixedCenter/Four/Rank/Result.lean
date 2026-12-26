module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Suitable
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Normal
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Classes
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Aggregate

/-! Normal and binned conditional matrix bounds for the
large-magnetization comparison. The random budgets are fixed multiples of
one bounded measurable sum, and all class choices are pointwise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank

open Filter PhaseDiagram Moderate
open Finset
open scoped Topology

open Variance (Tame chance)
open Precise (Config)

variable {N : ℕ+} {k n : ℕ} {p L M : ℝ}
  {H : Config (DyadicTorus k) N → ℝ}
  {K : (DyadicTorus k → Bool) → Config (DyadicTorus k) N →
    Matrix (DyadicTorus k) (DyadicTorus k) ℝ}

private theorem charge {Y : Outcome (DyadicTorus k) N}
    (hy : chance p H Y ≤ L^3 * Fintype.card (DyadicTorus k))
    {c d : ℝ} (hc : 0 ≤ c) (hd : c * L^3 ≤ d) :
    chance p H (fun ω σ => c * Y ω σ) ≤ d * Fintype.card (DyadicTorus k) := by
  rw [Variance.chance_const_mul]
  refine (mul_le_mul_of_nonneg_left hy hc).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)

theorem result (h : Suitable p L M) (hH : Continuous H) (hK : ∀ ω σ, (K ω σ).PosSemidef)
    (hd : ∀ ω σ i, K ω σ i i ≤ 1) (hi : Input p L H K) :
    ∃ U V E F : Outcome (DyadicTorus k) N,
      (∀ ω, Tame (U ω)) ∧ (∀ ω, Tame (V ω)) ∧
      (∀ ω, Tame (E ω)) ∧ (∀ ω, Tame (F ω)) ∧
      (∀ ω σ, Upper.Normal (K ω σ) (U ω σ) (V ω σ)) ∧
      (∀ ω σ, Upper.Groups (K ω σ) M L (E ω σ) (F ω σ)) ∧
      chance p H U ≤ L^30 / √p * Fintype.card (DyadicTorus k) ∧
      chance p H V ≤ L^30 * p * Fintype.card (DyadicTorus k) ∧
      chance p H E ≤ L^30 * p * Fintype.card (DyadicTorus k) ∧
      chance p H F ≤ L^30 / M^2 * Fintype.card (DyadicTorus k) := by
  have hp := h.pos
  have hm := h.field
  have hl : 1 ≤ L := by linarith only [h.slack]
  have hl' := zero_lt_one.trans_le hl
  have hr : 1 ≤ 1 / √p := (one_le_div (by positivity)).mpr (Real.sqrt_le_one.mpr h.small)
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hr one_lt_two
  rw [pow_succ] at hn'
  obtain ⟨Y, ht, hy, hv, hb⟩ := hi.aggregate h hH (n := n) hn
  have hs (ω σ) := estimates h (hK ω σ) (hd ω σ) (n := n) hn hn'.le (hv ω σ) (hb ω σ)
  let cost (c : ℝ) : Outcome (DyadicTorus k) N := fun ω σ => c * Y ω σ
  have hc (c : ℝ) (ω) : Tame (cost c ω) := (ht ω).const_mul c
  have he : L^20 * L^3 ≤ L^30 := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hl (by decide)
  have hp' : chance p H (cost (L^20*p)) ≤ L^30 * p * Fintype.card (DyadicTorus k) := by
    refine charge hy (by positivity) ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right he hp.le
  have hq (q : ℝ) (hq : 0 < q) :
      chance p H (cost (L^20/q)) ≤ L^30 / q * Fintype.card (DyadicTorus k) := by
    refine charge hy (by positivity) ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right he hq.le
  refine ⟨cost (L^20/√p), cost (L^20*p), cost (L^20*p), cost (L^20/M^2),
    hc _, hc _, hc _, hc _, ?_, ?_, hq _ (by positivity), hp', hp', hq _ (by positivity)⟩
  · intro ω σ
    obtain ⟨_, hs'⟩ := hs ω σ
    exact hs'.normal
  · intro ω σ
    obtain ⟨_, hs'⟩ := hs ω σ
    exact hs'.groups h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank
end
