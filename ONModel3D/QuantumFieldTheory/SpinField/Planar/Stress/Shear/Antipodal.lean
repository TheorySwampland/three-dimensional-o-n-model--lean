module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.TwoPoint

/-! The three-point Ward coefficient at the two antipodal face diagonals
fixes the sign and size of each term in the radial shear measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Fixed Geometry
open scoped Topology

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ}

namespace Shear

theorem unit_radius (s : Bool) : radius (unitDiagonal s) = 1 := by
  rw [← faceDirection_two, faceDirection_unit]

theorem unit_ne_zero (s : Bool) : unitDiagonal s ≠ 0 := by
  rw [← faceDirection_two]
  exact faceDirection_ne_zero _ _

theorem unit_opposite (s : Bool) : unitDiagonal s ≠ -unitDiagonal s :=
  fun h => unit_ne_zero s (neg_eq_self.mp h.symm)

theorem shear_contraction (s : Bool) :
    contraction (polarization .shear) (Matrix.vecMulVec (unitDiagonal s) (unitDiagonal s)) =
      (direction s : ℝ) / 2 := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  cases s <;> norm_num [contraction, polarization, Matrix.vecMulVec_apply, Fin.sum_univ_succ,
    unitDiagonal, direction, ← mul_inv, h]

theorem triple (ht : HasStressThreePoint G Δ) (s : Bool) (i : Fin 2) :
    G 3 ![.inr (polarization .shear), .inl i, .inl i] ![0, unitDiagonal s, -unitDiagonal s] =
      -(3 * Δ) / (8 * Real.pi) * 2 ^ (3 - 2 * Δ) * ((direction s : ℝ) / 2) := by
  have hp := unit_ne_zero s
  rw [ht i i 0 _ _ hp.symm (neg_ne_zero.mpr hp).symm (unit_opposite s) _, ite_eq_left rfl]
  change _ * _ * contraction (polarization .shear) (threePointPolarization _ _ _) = _
  rw [threePointPolarization_antipodal hp, contraction_trace_adjustment, polarization_trace,
    radius_antipodal, zero_sub, zero_sub, neg_neg, radius_neg, unit_radius]
  simp only [mul_one, one_pow, div_one, inv_one, one_smul, mul_zero, sub_zero]
  exact congrArg (_ * ·) (shear_contraction s)

/-- Each exterior pair is a fixed spectator configuration in the point splitting. -/
theorem tendsto_split (hs : HasPointSplitting G Δ B) (ht : HasStressThreePoint G Δ)
    (s : Bool) (i : Fin 2) :
    Tendsto (fun h => splitStress G Δ B h (polarization .shear) 0 ![.inl i, .inl i]
      ![unitDiagonal s, -unitDiagonal s]) (𝓝[>] 0)
      (𝓝 (-(3 * Δ) / (8 * Real.pi) * 2 ^ (3 - 2 * Δ) * ((direction s : ℝ) / 2))) := by
  rw [← triple ht s i]
  have hp := unit_ne_zero s
  exact hs 2 ![.inl i, .inl i] ![unitDiagonal s, -unitDiagonal s] 0
    (injective_three hp.symm (neg_ne_zero.mpr hp).symm (unit_opposite s))
    _ (polarization_symm .shear)

end Shear

/-- A zero denominator makes the split tensor identically zero. This
contradicts the prescribed three-point response at a unit diagonal. -/
theorem nonzero_of_splitting (hΔ : 0 < Δ) (hs : HasPointSplitting G Δ B)
    (ht : HasStressThreePoint G Δ) : B ≠ 0 := by
  rintro rfl
  have h := Shear.tendsto_split hs ht true 0
  simp only [splitStress, mul_zero, div_zero, zero_mul] at h
  have he := tendsto_nhds_unique h tendsto_const_nhds
  norm_num [direction] at he
  exact he.elim hΔ.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
