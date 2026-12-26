module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Prefix

/-! A same-sign third moment pays for the local loss after Young's inequality.
This keeps the choice of parameter independent of the radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open PhaseDiagram Transfer
open FixedCenter.Large.Plane (charge)

namespace Rotor

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E)

theorem moment_nonneg (x : V) (k : ℕ) : 0 ≤ R.moment x k := R.read_nonneg _

/-- Double-angle Gram lower bound, specialized to the two angular moments. -/
theorem moment_five (x : V) : R.moment x 2 * R.moment x 1 ^ 5 ≤ R.moment x 3 := by
  have h4 : R.moment x 1 ^ 4 ≤ R.moment x 2 := by
    rw [moment, pow_one]
    exact XY.fourier_power_le _ R.rate_nonneg _ 2
  have h3 : R.moment x 1 ^ 2 * R.moment x 2 ^ 2 ≤ R.moment x 3 * R.moment x 1 := by
    have h := XY.fourier_pair_le (charge R.u R.v) R.rate_nonneg
      (XY.evaluation x) (XY.evaluation x ^ 2)
    rw [← pow_succ', show XY.evaluation x ^ 2 / XY.evaluation x = XY.evaluation x by
      rw [sq, mul_div_cancel_right]] at h
    simpa only [moment, read, pow_one] using h
  rcases (R.moment_nonneg x 1).eq_or_lt with hm | hm
  · rw [← hm, zero_pow (by decide : 5 ≠ 0), mul_zero]
    exact R.moment_nonneg _ _
  apply le_of_mul_le_mul_right _ hm
  refine le_trans ?_ h3
  have ha := R.moment_nonneg x 2
  have h := mul_le_mul_of_nonneg_left h4 (mul_nonneg (sq_nonneg (R.moment x 1)) ha)
  linarith only [h]

theorem moment_young (x : V) {t : ℝ} (ht : 0 < t) :
    R.moment x 2 * R.moment x 1 ≤
      t * R.moment x 2 + (t^4)⁻¹ * R.moment x 3 := by
  have ha := R.moment_nonneg x 2
  have hm := R.moment_nonneg x 1
  rcases le_total (R.moment x 1) t with h | h
  · exact ((mul_le_mul_of_nonneg_left h ha).trans_eq (mul_comm _ _)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (R.moment_nonneg x 3)))
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg ht.le ha))
  rw [le_inv_mul_iff₀ (by positivity : 0 < t ^ 4)]
  refine le_trans ?_ (R.moment_five x)
  have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le h 4) (mul_nonneg ha hm)
  exact h4.trans_eq (by ring)

/-- The two endpoint terms before path reversal. -/
def cost (t : V → ℝ) (x : V) : Reading V :=
  t x • R.raw x 2 + ((t x)^4)⁻¹ • R.raw x 3

theorem local_cost {t : V → ℝ} (ht : ∀ y, 0 < t y) (x : V) {q : V → ℝ} (h : q ≤ 1) :
    (R.weaken q).moment x 2 * R.M x q ≤ R.cost t x q := by
  have hs := Real.sqrt_le_one.mpr (show q x ≤ 1 from h x)
  have hm := (R.weaken q).moment_nonneg x 1
  have ha := (R.weaken q).moment_nonneg x 2
  have hZ := R.Z_pos q
  have h1 := mul_le_of_le_one_left hm hs
  have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h1 ha).trans
    ((R.weaken q).moment_young x (ht x))) hZ.le
  simp only [cost, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, M_eq, raw_eq]
  linarith only [h2]

end Rotor

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
