module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! The continuum value of the two antipodal meters in the Ward unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Fixed

/-- The prescribed lattice direction viewed in the continuum. -/
def rayPoint (c : Part) : Point 2 := fun i => (ray c i : ℝ)

theorem rayPoint_ne_zero (c : Part) : rayPoint c ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  cases c <;> norm_num [rayPoint, ray] at h0

theorem rayPoint_distinct (c : Part) : rayPoint c ≠ -rayPoint c :=
  fun h => rayPoint_ne_zero c (neg_eq_self.mp h.symm)

theorem polarization_trace (c : Part) : (polarization c).trace = 0 := by
  cases c <;> norm_num [polarization, Matrix.trace, Fin.sum_univ_three]

theorem polarization_symm (c : Part) : (polarization c).IsSymm := by
  change (polarization c).transpose = _
  ext i j
  cases c <;> fin_cases i <;> fin_cases j <;> rfl

theorem polarization_norm (c : Part) :
    contraction (polarization c) (polarization c) =
      match c with | .diagonal => 2 | .shear => 1 / 2 := by
  cases c <;> norm_num [contraction, polarization, Fin.sum_univ_three]

theorem polarization_ray (c : Part) :
    let v := rayPoint c
    let u := (radius v)⁻¹ • v
    contraction (polarization c) (Matrix.vecMulVec u u) =
      match c with | .diagonal => 1 | .shear => 1 / 2 := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  cases c <;> norm_num [contraction, polarization, Fin.sum_univ_succ, rayPoint, ray, radius,
    Matrix.vecMulVec_apply, ← mul_inv, h]

theorem polarization_ray_pos (c : Part) :
    let v := rayPoint c
    let u := (radius v)⁻¹ • v
    0 < contraction (polarization c) (Matrix.vecMulVec u u) := by
  dsimp only
  rw [polarization_ray]
  cases c <;> norm_num

theorem contraction_trace_adjustment (A D : Tensor) (t : ℝ) :
    contraction A (D - t • (1 : Tensor)) = contraction A D - t * A.trace := by
  simp only [contraction, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib]
  simp [Matrix.trace, Finset.mul_sum, mul_comm]

end Fixed

open Geometry Fixed

/-- Only the unoriented angular dyad remains at a centered antipodal pair. -/
theorem threePointPolarization_antipodal {v : Point 2} (hv : v ≠ 0) :
    threePointPolarization 0 v (-v) =
      Matrix.vecMulVec ((radius v)⁻¹ • v) ((radius v)⁻¹ • v) - (1 / 3 : ℝ) • (1 : Tensor) := by
  have hr := radius_pos hv
  have hm : inversion v - inversion (-v) = (2 * (radius v ^ 2)⁻¹) • v := by
    rw [inversion, inversion, radius_neg, smul_neg, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  unfold threePointPolarization
  simp only [sub_zero, hm, radius_smul (show 0 ≤ 2 * (radius v ^ 2)⁻¹ by positivity)]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

theorem unitTwoPoint_antipodal {v : Point 2} (hv : v ≠ 0)
    (hK : UnitTwoPoint K Δ) (i : Fin 2) :
    K 2 ![i, i] ![v, -v] = (2 * radius v) ^ (-2 * Δ) := by
  rw [hK i i v (-v) (fun h => hv (neg_eq_self.mp h.symm))]
  rw [interaction_radius, radius_antipodal]
  simp

theorem unitTwoPoint_antipodal_pos {v : Point 2} (hv : v ≠ 0)
    (hK : UnitTwoPoint K Δ) (i : Fin 2) :
    0 < K 2 ![i, i] ![v, -v] := by
  rw [unitTwoPoint_antipodal hv hK]
  exact Real.rpow_pos_of_pos (mul_pos (by norm_num) (radius_pos hv)) _

/-- With two equal spin labels the ratio carries the Ward sign. -/
theorem antipodal_ratio (hG : HasStressThreePoint G Δ) (hK : UnitTwoPoint K Δ)
    {v : Point 2} (hv : v ≠ 0) {A : Tensor} (ht : A.trace = 0) (i : Fin 2) :
    G 3 ![.inr A, .inl i, .inl i] ![0, v, -v] / K 2 ![i, i] ![v, -v] =
      -(3 * Δ) / (Real.pi * radius v ^ 3) *
        contraction A (Matrix.vecMulVec ((radius v)⁻¹ • v) ((radius v)⁻¹ • v)) := by
  have hr := radius_pos hv
  have hp : 0 < 2 * radius v := by positivity
  have hw := (Real.rpow_pos_of_pos hp (-2 * Δ)).ne'
  have hpow : (2 * radius v) ^ (3 - 2 * Δ) =
      (2 * radius v) ^ 3 * (2 * radius v) ^ (-2 * Δ) := by
    rw [show (3 : ℝ) - 2 * Δ = 3 + -2 * Δ by ring, Real.rpow_add hp]
    norm_num
  rw [hG i i 0 v (-v) hv.symm (neg_ne_zero.mpr hv).symm
    (fun h => hv (neg_eq_self.mp h.symm)) A, ite_eq_left rfl, radius_antipodal,
    zero_sub, zero_sub, neg_neg, radius_neg, hpow, unitTwoPoint_antipodal hv hK]
  change _ * _ * contraction A (threePointPolarization 0 v (-v)) / _ = _
  rw [threePointPolarization_antipodal hv, contraction_trace_adjustment, ht, mul_zero, sub_zero]
  field_simp
  norm_num

namespace Fixed

/-- Both cubically inequivalent meters read −1 on the continuum tensor, so
the minus sign in the definition of the fixed observable gives value +1. -/
theorem antipodal_normalization (hG : HasStressThreePoint G Δ) (hK : UnitTwoPoint K Δ)
    (hd : 0 < Δ) (c : Part) (i : Fin 2) :
    let v := rayPoint c
    let u := (radius v)⁻¹ • v
    (Real.pi * radius v ^ 3 / (3 * Δ * contraction (polarization c) (Matrix.vecMulVec u u))) *
      (G 3 ![.inr (polarization c), .inl i, .inl i] ![0, v, -v] / K 2 ![i, i] ![v, -v]) = -1 := by
  dsimp only
  have hr := radius_pos (rayPoint_ne_zero c)
  have hc := polarization_ray_pos c
  dsimp only at hc
  rw [antipodal_ratio hG hK (rayPoint_ne_zero c) (polarization_trace c) i]
  field_simp
  simp only [one_div, div_self hc.ne']

end Fixed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
