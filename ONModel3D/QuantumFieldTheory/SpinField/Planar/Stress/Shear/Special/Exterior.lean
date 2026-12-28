module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Special.Chart

/-! Special motion of the exterior legs parameterized by inversion.
The scalar weights cancel the radial normalization exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Stress.Geometry Matrix Insertion
open scoped Topology ContDiff

namespace WardFlux
namespace Chart

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {u : Point 2} {j : Fin 3}
    {n : ℕ} {x : Config 2 n}

private theorem distance_shift (v : Point 2) (j : Fin 3) (t : ℝ) :
    radius (v - t • axis j) ^ 2 = radius v ^ 2 - 2 * t * v j + t ^ 2 := by
  have he : (axis (d := 2) j) ⬝ᵥ axis j = 1 := by
    rw [← radius_sq, radius_axis, one_pow]
  have hf : v ⬝ᵥ axis j = v j := by simp [axis]
  have hg : axis j ⬝ᵥ v = v j := (dotProduct_comm _ _).trans hf
  simp only [radius_sq, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, he, hf, hg]
  ring

theorem den_inversion (hu : u ≠ 0) (j : Fin 3) (t : ℝ) :
    den j t (inversion u) = radius (u - t • axis j) ^ 2 / radius u ^ 2 := by
  have hp := (radius_pos hu).ne'
  rw [den, distance_shift, Radial.inv_radius hu,
    show inversion u j = (radius u ^ 2)⁻¹ * u j from rfl]
  field_simp

theorem move_inversion (hu : u ≠ 0) (j : Fin 3) (t : ℝ) :
    move j t (inversion u) = inversion (u - t • axis j) := by
  have hp := (radius_pos hu).ne'
  rw [move, den_inversion hu, Radial.inv_radius hu, inversion, inversion]
  funext k
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, inv_pow, div_eq_mul_inv]
  field_simp

theorem step_move (hy : Radial.Good (Radial.step x j t)) (k : Fin n) :
    move j t (inversion (Radial.step x j t k)) = inversion (x k) := by
  rw [move_inversion (hy.2.1 k)]
  simp [Radial.step, Radial.translation]

theorem step_den (hy : Radial.Good (Radial.step x j t)) (k : Fin n) :
    den j t (inversion (Radial.step x j t k)) =
      radius (x k) ^ 2 / radius (Radial.step x j t k) ^ 2 := by
  rw [den_inversion (hy.2.1 k)]
  simp [Radial.step, Radial.translation]

theorem step_den_pos (hx : Radial.Good x) (hy : Radial.Good (Radial.step x j t)) (k : Fin n) :
    0 < den j t (inversion (Radial.step x j t k)) := by
  rw [step_den hy]
  exact div_pos (sq_pos_of_pos (radius_pos (hx.2.1 k))) (sq_pos_of_pos (radius_pos (hy.2.1 k)))

theorem power_sq (v : Point 2) (d : ℝ) : (radius v ^ 2) ^ d = radius v ^ (2 * d) := by
  simpa only [Nat.cast_ofNat] using
    (Real.rpow_natCast_mul (show 0 ≤ radius v from Real.sqrt_nonneg _) 2 d).symm

theorem step_factor (hx : Radial.Good x) (hy : Radial.Good (Radial.step x j t)) (Δ : ℝ) :
    (∏ k, den j t (inversion (Radial.step x j t k)) ^ Δ) * radialFactor Δ x =
      radialFactor Δ (Radial.step x j t) := by
  rw [radialFactor, radialFactor, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [step_den hy, Real.div_rpow (sq_nonneg _) (sq_nonneg _), power_sq, power_sq]
  have hp := (Real.rpow_pos_of_pos (radius_pos (hx.2.1 k)) (2 * Δ)).ne'
  field_simp

end Chart
end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
