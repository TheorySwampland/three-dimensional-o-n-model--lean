module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Level

/-! Normalize the scalar cost of a dyadic block by p times its
radius. A common majorant of these normalized costs suffices at every
admissible level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank

open Filter PhaseDiagram Moderate
open Finset
open scoped Topology

open Variance (Tame chance)
open Precise (Config)

variable {N : ℕ+} {k n i : ℕ} {p L M Y w : ℝ}

variable {A : Matrix (DyadicTorus k) (DyadicTorus k) ℝ}

theorem Budget.mono {R : ℕ} (h : Budget A L R w) (hy : w ≤ Y) : Budget A L R Y := by
  obtain ⟨e, he, ht⟩ := h
  exact ⟨e, he, ht.trans (sub_le_sub_right hy e)⟩

theorem Budget.scale (h : Budget A L (2^i) w) (hL : 0 < L) :
    ∃ e, Scale A (Spectral.difference (2^i)) (price L i) e ∧
      lowTail A (Spectral.difference (2^i)) (L / radius i) + e ≤ w := by
  obtain ⟨e, he, ht⟩ := h
  have hr : 0 < (2:ℕ)^i := by positivity
  have hs := of_high (by positivity) hr he
  refine ⟨e, ?_, ?_⟩
  · simpa only [price, radius, Nat.cast_pow, Nat.cast_ofNat] using hs
  · simpa only [radius, Nat.cast_pow, Nat.cast_ofNat] using le_sub_iff_add_le.mp ht

theorem Budget.nonneg (h : Budget A L (2^i) w) (hL : 0 < L) : 0 ≤ w := by
  obtain ⟨_, he, ht⟩ := h.scale hL
  exact (add_nonneg (lowTail_nonneg _ _ _) he.error_nonneg).trans ht

theorem estimates (h : Suitable p L M) (hA : A.PosSemidef) (hd : ∀ x, A x x ≤ 1)
    (hn : radius n ≤ 1 / √p) (hn' : 1 / √p ≤ radius n * 2)
    (hv : (Fintype.card (DyadicTorus k) : ℝ) ≤ Y) (hy : ∀ j ≤ n, Budget A L (2^j) (p * radius j * Y)) :
    ∃ f, Estimates A p L Y n (fun j => Spectral.difference (2^j)) f := by
  have hL : 0 < L := by linarith only [h.slack]
  choose! f hs ht using fun j hj => (hy j hj).scale hL
  exact ⟨f, hA, hd, h.slack, h.pos, hv, h.levels n hn, hn, hn', hs, ht⟩

variable {H : Config (DyadicTorus k) N → ℝ} {K : (DyadicTorus k → Bool) → Config (DyadicTorus k) N → Matrix (DyadicTorus k) (DyadicTorus k) ℝ}

theorem Input.normalized (hi : Input p L H K) (h : Suitable p L M) (i : ℕ)
    (hr : radius i ≤ 1 / √p) :
    ∃ W : Outcome (DyadicTorus k) N, (∀ ω, Tame (W ω)) ∧ chance p H W ≤ L * (Fintype.card (DyadicTorus k) : ℝ) ∧
      (∀ ω σ, 0 ≤ W ω σ) ∧
      ∀ ω σ, Budget (K ω σ) L (2^i) (p * radius i * W ω σ) := by
  have h1 : p * (↑((2:ℕ)^i) : ℝ)^2 ≤ 1 := by
    simpa [radius] using admissible h.pos (radius_pos i).le hr
  obtain ⟨W, hw, he, hb⟩ := hi (2^i) (by positivity) h1
  have hp := mul_pos h.pos (radius_pos i)
  have hL : 0 < L := by linarith only [h.slack]
  refine ⟨fun ω σ => (p * radius i)⁻¹ * W ω σ, fun ω => (hw ω).const_mul _, ?_,
    fun ω σ => mul_nonneg (inv_nonneg.mpr hp.le) ((hb ω σ).nonneg hL), fun ω σ => ?_⟩
  · rw [Variance.chance_const_mul (p := p) (H := H) (F := W), inv_mul_le_iff₀ hp]
    refine he.trans_eq ?_
    simp only [Nat.cast_pow, Nat.cast_ofNat, radius]
    ring
  · rw [mul_inv_cancel_left₀ hp.ne']
    exact hb ω σ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank
end
