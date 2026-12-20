module

public import ONModel3D.StatisticalMechanics.CenterKernel.Error
public import ONModel3D.StatisticalMechanics.CenterKernel.Strip
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the pointwise prediction estimates along a separated segment,
center-kernel/rigid.md, lines 85–90, and latent.md, line 63. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel.Comparison

variable {N : ℕ+}

theorem path_bound (c : Comparison N) (hβ : 0 < c.β) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b+1 ≤ c.L) (σ τ : SpinConfiguration N)
    {δ T : ℝ} (hd : 0 < δ) (ht : 0 < T)
    (hs : ∀ j ∈ Finset.Icc a b, δ^2/2 ≤ c.posterior j σ - c.posterior j τ)
    (he : (∑ j ∈ Finset.Ico a b, (c.loss j σ + c.loss j τ)) ≤ 16/δ^2) :
    δ^4/4 * (((b-a+1:ℕ):ℝ)-1) ≤
      4*c.β*distance (c.band a b) σ τ/T + 32*Real.exp T/δ^2 := by
  have h (j : ℕ) (hj : j ∈ Finset.Ico a b) :
      δ^4/4 ≤ 2 * c.β * (distance (c.layer j) σ τ + distance (c.layer (j+1)) σ τ) / T +
        2 * Real.exp T * (c.loss j σ + c.loss j τ) := by
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hj
    rw [show δ^4/4 = (δ^2/2)^2 by ring]
    exact (pow_le_pow_left₀ (by positivity) (hs j (Finset.mem_Icc.mpr ⟨hl,hu.le⟩)) 2).trans
      (c.pair_le hβ.le (ha.trans hl) (by omega) σ τ ht)
  have hh := Finset.sum_le_sum h
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm _ (δ^4/4),
    Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum] at hh
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  refine hh.trans (add_le_add ?_ ?_)
  · apply div_le_div_of_nonneg_right _ ht.le
    refine (mul_le_mul_of_nonneg_left (distance_sum c.k c.L c.mode ha hab σ τ)
      (by positivity : 0 ≤ 2*c.β)).trans_eq ?_
    unfold band
    ring
  · exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*Real.exp T)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel.Comparison
