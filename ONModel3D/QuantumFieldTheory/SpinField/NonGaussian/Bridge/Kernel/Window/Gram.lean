module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The comparison after exposing the loops meeting a set, as in
`switch/background.md` (1). The two losses belong to the two shorter
bridges. No division by an exposed vacuum weight occurs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window

open scoped InnerProductSpace

/-- Scalar version for unnormalized sums. Here `a,b` are the two responses
through a mark, `L,M` their losses on the exposed set, and `S` the mass
of visiting the mark while avoiding the set. The quadratic inequality
tests the Gram matrix in the direction `(b,a,-2ab)`. -/
theorem joint_le_of_quadratic {a b L M S U V R T : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hS : 0 ≤ S) (hU : U ≤ a ^ 2) (hV : V ≤ b ^ 2)
    (hR : a - L ≤ R) (hT : b - M ≤ T)
    (hq : 0 ≤ b ^ 2 * U + a ^ 2 * V + 4 * (a*b) ^ 2 + 2 * a*b*S -
      4 * a * b ^ 2 * R - 4 * a ^ 2 * b * T) :
    a*b - S ≤ 2 * (b*L + a*M) := by
  rcases (mul_nonneg ha hb).eq_or_lt with h | h
  · rw [← h]
    exact (sub_nonpos.mpr hS).trans (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (a*b) by positivity)
  linarith only [hq, mul_le_mul_of_nonneg_left hU (sq_nonneg b),
    mul_le_mul_of_nonneg_left hV (sq_nonneg a),
    mul_le_mul_of_nonneg_left hR (show 0 ≤ a * b ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hT (show 0 ≤ a ^ 2 * b by positivity)]

/-- The common Gram comparison. The smaller endpoint factors only
decrease the projections on `e`, as recorded by `hR` and `hT`. -/
theorem joint_le_of_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b L M : ℝ} {u v e : H}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hS : 0 ≤ ⟪u,v⟫_ℝ) (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) (he : ‖e‖ = 1)
    (hR : a - L ≤ ⟪u,e⟫_ℝ) (hT : b - M ≤ ⟪v,e⟫_ℝ) :
    a*b - ⟪u,v⟫_ℝ ≤ 2 * (b*L + a*M) := by
  have hU := pow_le_pow_left₀ (norm_nonneg _) hu 2
  have hV := pow_le_pow_left₀ (norm_nonneg _) hv 2
  refine joint_le_of_quadratic ha hb hL hM hS hU hV hR hT ?_
  have h := sq_nonneg ‖b • u + a • v - (2*a*b) • e‖
  rw [← real_inner_self_eq_norm_sq] at h
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right] at h
  simp only [real_inner_self_eq_norm_sq,
    real_inner_comm u v,real_inner_comm u e,real_inner_comm v e,he] at h
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window
end
