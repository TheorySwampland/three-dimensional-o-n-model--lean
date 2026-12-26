module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Budget

/-! Sum the normalized scalar costs. Uniform bounds on their
means pass to the sum without integrating a choice of eigenvectors. -/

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

private theorem expectation_sum {J : Type} [Fintype J] {W : J → Outcome (DyadicTorus k) N}
    (hH : Continuous H) (ht : ∀ j ω, Tame (W j ω)) :
    chance p H (fun ω σ => ∑ j, W j ω σ) = ∑ j, chance p H (W j) := by
  unfold chance
  have he (ω) := Precise.mean_sum hH univ (fun j => ht j ω)
  simp only [he, Finset.mul_sum]
  exact Finset.sum_comm

theorem Input.aggregate (hi : Input p L H K) (h : Suitable p L M)
    (hH : Continuous H) (hn : radius n ≤ 1 / √p) :
    ∃ Y : Outcome (DyadicTorus k) N, (∀ ω, Tame (Y ω)) ∧ chance p H Y ≤ L^3 * (Fintype.card (DyadicTorus k) : ℝ) ∧
      (∀ ω σ, (Fintype.card (DyadicTorus k) : ℝ) ≤ Y ω σ) ∧
      ∀ ω σ j, j ≤ n → Budget (K ω σ) L (2^j) (p * radius j * Y ω σ) := by
  have hL : 1 ≤ L := by linarith only [h.slack]
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hs (j : Fin (n+1)) :=
    hi.normalized h j.val ((radius_mono (Nat.le_of_lt_succ j.isLt)).trans hn)
  choose W ht he hw ha using hs
  let Z : Outcome (DyadicTorus k) N := fun ω σ => ∑ j, W j ω σ
  have hz (ω) : Tame (Z ω) := Precise.tame_sum _ fun j => ht j ω
  have hc (_ω : DyadicTorus k → Bool) : Tame (fun _ : Config (DyadicTorus k) N => (Fintype.card (DyadicTorus k) : ℝ)) := Variance.tame_const _
  refine ⟨fun ω σ => (Fintype.card (DyadicTorus k) : ℝ) + Z ω σ, fun ω => (hc ω).add (hz ω), ?_,
    fun ω σ => le_add_of_nonneg_right (sum_nonneg fun j _ => hw j ω σ), ?_⟩
  · rw [Variance.chance_add hH hc hz,
      Variance.chance_const (fun _ => rfl) (LayerBridge.Capacity.mean_const hH _)]
    have he' : chance p H Z ≤ L^2 * (Fintype.card (DyadicTorus k) : ℝ) := by
      rw [show chance p H Z = _ from expectation_sum hH ht]
      refine (sum_le_sum fun j _ => he j).trans ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      exact (mul_le_mul_of_nonneg_right (h.levels n hn)
        (by positivity : 0 ≤ L * (Fintype.card (DyadicTorus k) : ℝ))).trans_eq (by ring)
    have h1 : 1 ≤ L^2 := one_le_pow₀ hL
    have h2 : 1 + L^2 ≤ L^3 := by
      have h2 := absorb (i := 2) (j := 3) h.slack (show (2:ℝ) ≤ 1024 by norm_num) (by decide)
      linarith only [h1, h2]
    linarith only [he', mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ)
      (Fintype.card (DyadicTorus k)))]
  · intro ω σ j hj
    let i : Fin (n+1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have hi : W i ω σ ≤ Z ω σ := single_le_sum (f := fun a => W a ω σ)
      (fun a _ => hw a ω σ) (mem_univ i)
    refine (ha i ω σ).mono ?_
    exact mul_le_mul_of_nonneg_left (hi.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
      (mul_nonneg h.pos.le (radius_pos _).le)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank
end
