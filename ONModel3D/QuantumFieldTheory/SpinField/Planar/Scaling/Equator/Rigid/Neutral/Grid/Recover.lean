module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid.Integer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Record

/-! Recover the two physical configurations directly from the integer
matching equations, with the original spacing on the reciprocal mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid

open Critical.Interaction (radius)
open QFTInfra.Foundation (Config)
open UniqueCFT.Kelvin (positions)
open Critical (reciprocal)

theorem Matching.recover {n R : ℕ} {X Y : Fin n → Site} (h : Matching R X Y)
    (hR : 0 < R) : ∃ x : Config 2 n, Surface x ∧ Lift R x X ∧ Lift R (positions x) Y := by
  have hr : (R : ℝ) ≠ 0 := (Nat.cast_pos.mpr hR).ne'
  let x : Config 2 n := fun i j => (X i j : ℝ) / R
  have hx : Lift R x X := fun i j => (mul_div_cancel₀ _ hr).symm
  have hu : Function.Injective x := by
    intro i j he
    apply h.1
    funext k
    exact Int.cast_injective (α := ℝ) (by rw [hx i k,hx j k,he])
  have hs : Surface x := by
    have hp := congrArg (Int.cast (R := ℝ)) h.2.1
    push_cast at hp
    simp only [hx.length, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.prod_pow] at hp
    change ((R:ℝ)^2)^n * size x ^ 2 = ((R:ℝ)^2)^n at hp
    have ht : size x ^ 2 = 1 :=
      mul_left_cancel₀ (pow_ne_zero n (pow_ne_zero 2 hr)) (hp.trans (mul_one _).symm)
    have hnn : 0 ≤ size x := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
    exact ⟨hu, (sq_eq_sq₀ hnn zero_le_one).mp (ht.trans (one_pow _).symm)⟩
  refine ⟨x,hs,hx,fun i j => ?_⟩
  have hv := congrArg (Int.cast (R := ℝ)) (h.2.2 i j)
  push_cast at hv
  rw [hx.length, hx i j, mul_assoc] at hv
  have hz := pow_ne_zero 2 (Collision.radius_pos (hs.away i)).ne'
  apply mul_left_cancel₀ hz
  rw [← mul_assoc, show radius (x i) ^ 2 * (R : ℝ) * positions x i j =
      R * (x i j) by
    change radius (x i) ^ 2 * (R : ℝ) * ((radius (x i) ^ 2)⁻¹ * x i j) = _
    rw [mul_comm _ (R:ℝ), mul_assoc, mul_inv_cancel_left₀ hz]]
  exact mul_left_cancel₀ (pow_ne_zero 2 hr) hv

theorem scale_reciprocal {R k : ℕ} (hR : 0 < R) (hk : 0 < k) :
    scale R (reciprocal (R*k) (Nat.mul_pos hR hk)) = k := by
  have hr : (R : ℝ) ≠ 0 := (Nat.cast_pos.mpr hR).ne'
  simp only [scale, reciprocal, inv_inv, Nat.cast_mul, mul_div_cancel_left₀ _ hr,
    Nat.floor_natCast]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid
