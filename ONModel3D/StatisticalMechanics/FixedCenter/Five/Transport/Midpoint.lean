module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Inverse
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Midpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two one-sided Hessian bounds on the contact set give positive semidefinite
weighted derivatives of the two endpoint recoveries. The midpoint has equal weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {a : ι → ℝ} {D : Matrix ι ι ℝ} {r : ℝ}

theorem weighted_recoveryMatrix (ha : ∀ i, 0 < a i) (D : Matrix ι ι ℝ) (r : ℝ) :
    diagonal a * recoveryMatrix a D r = diagonal a + r • D := by
  rw [recoveryMatrix, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    ← Matrix.mul_assoc, diagonal_mul_diagonal]
  simp [mul_inv_cancel₀ (ha _).ne', diagonal_one]

private theorem recovery_posSemidef (ha : ∀ i, 0 < a i) (hD : D.IsHermitian)
    (hpos : ∀ v, 0 ≤ (∑ i, a i * (v i) ^ 2) + r * ((D *ᵥ v) ⬝ᵥ v)) :
    (diagonal a * recoveryMatrix a D r).PosSemidef := by
  rw [weighted_recoveryMatrix ha]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((isHermitian_diagonal a).add (hD.smul (by simp [IsSelfAdjoint]))) fun v => ?_
  have e : v ⬝ᵥ (diagonal a *ᵥ v) = ∑ i, a i * (v i) ^ 2 := by
    unfold dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal]
    ring
  rw [star_trivial, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    e, dotProduct_comm v (D *ᵥ v)]
  exact hpos v

theorem recovery_sum (a : ι → ℝ) (D : Matrix ι ι ℝ) :
    recoveryMatrix a D (1 / 2) + recoveryMatrix a D (1 / 2 - 1) =
      (2 : ℝ) • (1 : Matrix ι ι ℝ) := by
  ext i j
  simp only [recoveryMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem recovery_posDef (ha : ∀ i, 0 < a i)
    (hs : ∀ u v, (D *ᵥ u) ⬝ᵥ v = (D *ᵥ v) ⬝ᵥ u)
    (hb : ∀ v, -((1 / 2 : ℝ)⁻¹) * (∑ i, a i * (v i) ^ 2) ≤ (D *ᵥ v) ⬝ᵥ v ∧
      (D *ᵥ v) ⬝ᵥ v ≤ (1 - 1 / 2 : ℝ)⁻¹ * (∑ i, a i * (v i) ^ 2))
    (hx : IsUnit (recoveryMatrix a D (1 / 2)).det)
    (hy : IsUnit (recoveryMatrix a D (1 / 2 - 1)).det) :
    (diagonal a * (recoveryMatrix a D (1 / 2 - 1) * (recoveryMatrix a D (1 / 2))⁻¹)).PosDef := by
  have hD : D.IsHermitian := by
    apply isHermitian_iff_isSymm.mpr
    ext i j
    simpa [dotProduct_single, mulVec_single_one] using hs (Pi.single i 1) (Pi.single j 1)
  refine Linear.midpoint_posDef ha (recovery_posSemidef ha hD ?_)
    (recovery_posSemidef ha hD ?_) (recovery_sum a D) hx hy
  · intro v
    linarith only [(hb v).1]
  · intro v
    linarith only [(hb v).2]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
