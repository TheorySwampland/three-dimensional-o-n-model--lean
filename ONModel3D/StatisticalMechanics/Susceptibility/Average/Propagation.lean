module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Price

/-! Summing over initial segments gives the XY estimate from the one-step
bound on the differential loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open Transfer

namespace Rotor

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E) {L C : ℝ}

/-- The constants for the third and fourth angular moments. -/
def factor (L : ℝ) : ℝ :=
  2 * Real.exp (2 * Degree.allowance L 2) + 2 * Real.exp (2 * Degree.allowance L 3)

theorem factor_pos (L : ℝ) : 0 < factor L := by unfold factor; positivity

theorem reverse_cost (h : R.Limited L) (hL : 0 ≤ L) (n : ℕ) {t : V → ℝ}
    (ht : ∀ x, 0 < t x) (x : V) :
    out R.f (paths R.base n (put x (R.cost t x))) 1 ≤
      factor L * (R.Z 1 * (t x * R.moment x 3 + ((t x)^4)⁻¹ * R.moment x 4)) := by
  have h₁ := R.reverse_bound h hL n x 2
  have h₂ := R.reverse_bound h hL n x 3
  have ha := (ht x).le
  have hb : 0 ≤ ((t x)^4)⁻¹ := by positivity
  simp only [cost, map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)).trans ?_
  have hZ := (R.Z_pos 1).le
  have h3 := R.moment_nonneg x 3
  have h4 := R.moment_nonneg x 4
  rw [mul_add (R.Z 1), mul_add (factor L)]
  refine add_le_add ?_ ?_
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity) : 2 * Real.exp (2 * Degree.allowance L 2) ≤ factor L)
      (by positivity))
    ring
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity) : 2 * Real.exp (2 * Degree.allowance L 3) ≤ factor L)
      (by positivity))
    ring

theorem total_cost (h : R.Limited L) (hL : 0 ≤ L) (n : ℕ) {t : V → ℝ} (ht : ∀ x, 0 < t x) :
    out R.f (paths R.base n (R.cost t)) 1 ≤ factor L * (R.Z 1 * R.price t) := by
  rw [← sum_put (R.cost t), map_sum, map_sum, ContinuousMap.sum_apply, price,
    Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => R.reverse_cost h hL n ht x

def shortfall (x : V) : Reading V := ⟨R.gap x, R.continuous_gap x⟩

/-- The one-step estimate still to be proved. -/
def Propagates (C : ℝ) : Prop :=
  ∀ x q, 0 ≤ q → q ≤ 1 → R.gap x q ≤
    C * ((R.weaken q).moment x 2 * R.M x q) + Transfer.step R.base R.shortfall x q

/-- Sum over the length of a prefix and then reverse, with the remainder
estimated in the fixed graph. -/
theorem loss_le (h : R.Limited L) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hs : R.Propagates C) {t : V → ℝ} (ht : ∀ x, 0 < t x) :
    R.loss ≤ C * factor L * R.price t := by
  have hw : ∀ n, out R.f (paths R.base n (C • R.cost t)) 1 ≤
      C * (factor L * (R.Z 1 * R.price t)) := by
    intro n
    rw [map_smul, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (R.total_cost h hL n ht) hC
  have h1 := propagate R.base R.f R.field (G := R.shortfall)
    (fun x q hq hq' => (hs x q hq hq').trans (add_le_add
      (mul_le_mul_of_nonneg_left (R.local_cost ht x hq') hC) le_rfl)) hw
  rw [out_apply] at h1
  change (∑ x, R.f x * R.gap x 1) ≤ _ at h1
  rw [loss_gap] at h1
  exact le_of_mul_le_mul_left (h1.trans_eq (by ring)) (R.Z_pos 1)

end Rotor

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
