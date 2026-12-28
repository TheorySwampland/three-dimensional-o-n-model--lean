module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Surface
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.Ring

/-! A single positive dilation moves any tuple off the pole to
the product-one locus. Undoing that dilation on the two sides of
inversion produces precisely the conformal weight. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral

open Critical Critical.Interaction
open QFTInfra.Foundation (Point Config)
open UniqueCFT.Kelvin (positions)
open FirstZero.Ball (Away)

variable {n : ℕ} {x : Config 2 n} {r : ℝ}

theorem dilate (hr : 0 < r) (x : Config 2 n) : size (r • x) = r ^ n * size x := by
  have he (y : Point 2) : radius (r • y) = r * radius y := Stress.Geometry.radius_smul hr.le y
  simp only [size, Pi.smul_apply, he, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem exists_scale (hi : Function.Injective x) (hz : Away x) :
    ∃ r : ℝ, 0 < r ∧ Surface (r • x) := by
  by_cases hn : n = 0
  · subst n
    exact ⟨1, one_pos, Function.injective_of_subsingleton _, by simp [size]⟩
  have hp : 0 < size x := Finset.prod_pos fun i _ => Collision.radius_pos (hz i)
  let r := Real.exp (-(Real.log (size x)) / n)
  have hr : 0 < r := Real.exp_pos _
  refine ⟨r, hr, fun _ _ he => hi (smul_right_injective _ hr.ne' he), ?_⟩
  rw [dilate hr]
  unfold r
  rw [← Real.exp_mul_natCast, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn), Real.exp_neg,
    Real.exp_log hp, inv_mul_cancel₀ hp.ne']

theorem inverse_scale (hr : 0 < r) (x : Config 2 n) :
    positions (r • x) = r⁻¹ • positions x := by
  funext i
  have hh : radius (r • x i) = r * radius (x i) := Stress.Geometry.radius_smul hr.le _
  change (radius (r • x i) ^ 2)⁻¹ • (r • x i) = r⁻¹ • (radius (x i) ^ 2)⁻¹ • x i
  rw [hh, mul_pow, mul_inv, smul_smul, smul_smul, mul_right_comm, sq, mul_inv,
    mul_assoc r⁻¹ r⁻¹ r, inv_mul_cancel₀ hr.ne', mul_one]

theorem weight_scale (hr : 0 < r) (hx : Surface (r • x)) (d : ℝ) :
    FirstZero.Ball.weight d x = (r ^ (-(n:ℝ) * d)) ^ 2 := by
  have he := hx.2
  rw [dilate hr] at he
  have hv : size x = (r ^ n)⁻¹ := by
    rw [← one_div, eq_div_iff (pow_pos hr n).ne', mul_comm, he]
  have hw : FirstZero.Ball.weight d x = (size x) ^ (2*d) :=
    Real.finsetProd_rpow Finset.univ (fun i => radius (x i)) (fun _ _ => Real.sqrt_nonneg _) _
  rw [hw, hv, Real.inv_rpow (pow_pos hr n).le, ← Real.rpow_natCast_mul hr.le,
    ← Real.rpow_neg hr.le, ← Real.rpow_mul_natCast hr.le]
  congr 1
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral
