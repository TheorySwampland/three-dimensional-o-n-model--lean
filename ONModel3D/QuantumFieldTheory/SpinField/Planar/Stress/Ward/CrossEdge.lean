module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.MagneticWeight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Wick.Edge

/-! On reflection through the unit sphere, a cross edge gets an inverse scale
factor at each far endpoint. This records the power that cancels the nearest
leg's contribution to the radial norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace Insertion.Wick

open QFTInfra.CFT Radial Geometry

variable {n : ℕ} {a i : Fin n} {e : Equiv.Perm (Fin n)} {y : Config 2 n}
    {x u v : Point 2} {Δ r : ℝ}

theorem radius_comp (u v : Point 2) : radius u ≤ radius (u - v) + radius v := by
  have he (z : Point 2) : radius z = ‖WithLp.toLp 2 z‖ := by
    simp [radius, EuclideanSpace.norm_eq]
  simp only [he, WithLp.toLp_sub]
  exact norm_le_norm_sub_add _ _

theorem cross_edge_refined (hΔ : 0 < Δ) (hr : 0 < r)
    (hu : 2 ≤ r * radius u) (hv : 2 ≤ r * radius v) :
    r ^ Δ * (r ^ Δ * radius (inversion (r • v)) ^ (2 * Δ)) *
      radius (r • u - inversion (r • v)) ^ (-2 * Δ) ≤
        2 ^ (2 * Δ) * (r ^ (2 * Δ))⁻¹ *
          (radius u ^ (-2*Δ) * radius v ^ (-2*Δ)) := by
  have hu' : 0 < radius u := pos_of_mul_pos_right (by linarith : 0 < r * radius u) hr.le
  have hv' : 0 < radius v := pos_of_mul_pos_right (by linarith : 0 < r * radius v) hr.le
  have hn : r • v ≠ 0 := by
    intro he
    have ht : 2 ≤ radius (r • v) := by rwa [radius_smul hr.le]
    rw [he] at ht
    norm_num [radius] at ht
  have hd : r * radius u / 2 ≤ radius (r • u - inversion (r • v)) := by
    have he := radius_comp (r • u) (inversion (r • v))
    rw [radius_smul hr.le, inv_radius hn, radius_smul hr.le] at he
    have h1 := inv_lt_one_of_one_lt₀ (by linarith : 1 < r * radius v)
    linarith
  have hk : radius (inversion (r • v)) ^ (2 * Δ) = radius (r • v) ^ (-2 * Δ) := by
    rw [inv_radius hn, neg_mul, Real.inv_rpow (radius_pos hn).le, Real.rpow_neg (radius_pos hn).le]
  rw [hk, ← mul_assoc, dilation_cancel Δ hr v]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (by positivity) hd (by linarith : -2*Δ ≤ 0)) (Real.rpow_nonneg hv'.le _)).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow hr.le hu'.le, neg_mul,
    Real.rpow_neg hr.le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul]
  ring

theorem center_majorant (hΔ : 0 < Δ) (hr : 0 < r)
    (ha : Nearest x y a) (he : Last e a) (hy : Function.Injective y)
    (hi : 2 ≤ r * radius (y i - x)) :
    radius (y i - x) ^ (-2 * Δ) ≤
      (r ^ (2 * Δ)) ^ (if i = a then (1:ℤ) else 0) *
        (2 ^ (2 * Δ) * magneticVertex Δ e y i) := by
  have h₁ : 1 ≤ (2 : ℝ) ^ (2*Δ) := Real.one_le_rpow (by norm_num) (by positivity)
  by_cases hia : i = a
  · rw [ite_eq_left hia, zpow_one]
    have hd : r⁻¹ ≤ radius (y i - x) := by
      rw [inv_le_iff_one_le_mul₀ hr]
      linarith
    refine (Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hr) hd (by linarith)).trans ?_
    rw [Real.inv_rpow hr.le, neg_mul, Real.rpow_neg hr.le, inv_inv]
    exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le h₁ (one_le_magneticVertex _ _ _ _))
  rw [ite_eq_right hia, zpow_zero, one_mul]
  have hd : radius (y i - y a) / 2 ≤ radius (y i - x) := by
    have h := radius_comp (y i - y a) (x - y a)
    rw [sub_sub_sub_cancel_right, ← Geometry.radius_neg (x-y a), neg_sub] at h
    linarith only [h, ha i]
  have hp := radius_pos (sub_ne_zero.mpr (hy.ne hia))
  refine (Real.rpow_le_rpow_of_nonpos (half_pos hp) hd (by linarith)).trans ?_
  rw [Real.div_rpow hp.le (by norm_num), neg_mul, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    div_inv_eq_mul, mul_comm, ← neg_mul]
  exact mul_le_mul_of_nonneg_left (he.magneticVertex_edge Δ y hia) (by positivity)

def pricedVertex (Δ : ℝ) (e : Equiv.Perm (Fin n)) (y : Config 2 n) (i : Fin n) : ℝ :=
  ((2:ℝ) ^ (2 * Δ)) ^ 2 * magneticVertex Δ e y i

theorem magneticVertex_le (hΔ : 0 < Δ) (e : Equiv.Perm (Fin n))
    (y : Config 2 n) (i : Fin n) :
    magneticVertex Δ e y i ≤ pricedVertex Δ e y i :=
  le_mul_of_one_le_left (magneticVertex_nonneg _ _ _ _)
    (one_le_pow₀ (Real.one_le_rpow (by norm_num) (by positivity)))

theorem priced_nonneg (Δ : ℝ) (e : Equiv.Perm (Fin n)) (y : Config 2 n) (i : Fin n) :
    0 ≤ pricedVertex Δ e y i :=
  mul_nonneg (sq_nonneg _) (magneticVertex_nonneg _ _ _ _)

theorem cross_edge_price (hΔ : 0 < Δ) (hr : 0 < r)
    (ha : Nearest x y a) (he : Last e a) (hy : Function.Injective y)
    (hd : ∀ i, 2 ≤ r * radius (y i - x)) (i j : Fin n) :
    r ^ Δ * (r ^ Δ * radius (inversion (r • (y j-x))) ^ (2 * Δ)) *
      radius (r • (y i-x) - inversion (r • (y j-x))) ^ (-2 * Δ) ≤
    (r ^ (2 * Δ)) ^ ((if i = a then (1:ℤ) else 0) + (if j = a then 1 else 0) - 1) *
      (pricedVertex Δ e y i * pricedVertex Δ e y j) := by
  let R := r ^ (2 * Δ)
  let C := (2:ℝ) ^ (2 * Δ)
  have hR : 0 < R := by unfold R; positivity
  have hC : 1 ≤ C := Real.one_le_rpow (by norm_num) (by positivity)
  have h₁ := magneticVertex_nonneg Δ e y i
  have h₂ := magneticVertex_nonneg Δ e y j
  refine (cross_edge_refined hΔ hr (hd i) (hd j)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (center_majorant hΔ hr ha he hy (hd i))
    (center_majorant hΔ hr ha he hy (hd j)) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      (by positivity)) (by positivity)).trans ?_
  rw [zpow_sub₀ hR.ne', zpow_add₀ hR.ne', zpow_one, div_eq_mul_inv]
  unfold pricedVertex
  exact (show _ ≤ _ from by
    apply le_trans (le_mul_of_one_le_left (by positivity) hC)
    unfold C
    apply le_of_eq
    ring)

end Insertion.Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
