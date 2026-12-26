module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Mirror.Definition

/-! On dyadic grids reflection through the middle of the slab is
exact. The centers and separating planes also align once the mesh
is at least as fine as the chosen dyadic length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical

open Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Spatial (point point_apply index unit)
open QFTInfra.LatticeMaximalCorrelation (axisReflection Normal)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translationSite)
open Pole (tip tip_apply tip_coord)

theorem point_flip (n : ℕ) (l : Site) :
    point n (flip n l) = (Lower.wall (1/2)).mirror (point n l) := by
  funext i
  by_cases hi : i = 0
  · subst i
    change point n (flip n l) 0 = 2 * (1/2) - point n l 0
    rw [point_apply, point_apply, flip, axisReflection, Function.update_self,
      Int.cast_sub, sub_div, middle, Int.cast_pow, Int.cast_ofNat,
      div_self (by positivity : (2 : ℝ)^n ≠ 0)]
    ring
  simp [point_apply, flip, axisReflection, hi, Lower.wall, Ring.Wall.mirror]

theorem flip_flip (n : ℕ) (l : Site) : flip n (flip n l) = l := by
  simp only [flip, ← Normal.axis_mirror, Normal.mirror_mirror]

private theorem one_grid (n : ℕ) : 1 / unit n = (middle n : ℝ) := by
  simp [unit, middle]

private theorem grid_dyadic {r : ℝ} (hr : Dyadic r) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℤ, r / unit n = (k : ℝ) := by
  obtain ⟨m,rfl⟩ := hr
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨middle j, ?_⟩
  rw [unit, unit, div_inv_eq_mul, pow_add, ← mul_assoc,
    inv_mul_cancel₀ (by positivity : (2 : ℝ)^m ≠ 0), one_mul, middle, Int.cast_pow, Int.cast_ofNat]

private theorem flip_index {n : ℕ} {r : ℝ} {k : ℤ} (hk : r / unit n = (k : ℝ)) :
    flip n (index n (r • tip)) = index n ((1-r) • tip) := by
  funext i
  by_cases hi : i = 0
  · subst i
    simp only [flip, axisReflection, Function.update_self, index, translationSite,
      Pi.smul_apply, smul_eq_mul, tip_apply, mul_one, sub_div, one_grid, hk,
      Int.floor_sub_intCast, Int.floor_intCast]
  simp [flip, axisReflection, hi, index, translationSite, tip_coord]

theorem flip_index_zero (n : ℕ) : flip n (index n 0) = index n tip := by
  simpa using flip_index (n := n) (r := 0) (k := 0) (by simp)

theorem flip_index_ring {r : ℝ} (hr : Dyadic r) (Δ : ℝ) :
    ∀ᶠ n : ℕ in atTop, flip n (index n (Lower.zone Δ r).center) =
      index n (ringAt true Δ r).center := by
  filter_upwards [grid_dyadic hr] with n hn
  obtain ⟨k,hk⟩ := hn
  change flip n (index n (0 + r • tip)) = index n (tip + r • (-tip))
  rw [zero_add, smul_neg, ← sub_eq_add_neg, flip_index hk, sub_smul, one_smul]

theorem height_flip {c : ℝ} (hc : Dyadic c) :
    ∀ᶠ n : ℕ in atTop, (barrier true c).height n =
      2 * middle n - (Lower.wall c).height n := by
  filter_upwards [grid_dyadic hc] with n hn
  obtain ⟨k,hk⟩ := hn
  have hl : 2 * c / unit n = ((2 * k : ℤ) : ℝ) := by
    rw [mul_div_assoc, hk, Int.cast_mul, Int.cast_ofNat]
  have hr : 2 * (1-c) / unit n = ((2 * middle n - 2 * k : ℤ) : ℝ) := by
    rw [mul_div_assoc, sub_div, one_grid, hk, mul_sub, Int.cast_sub, Int.cast_mul,
      Int.cast_mul, Int.cast_ofNat]
  change ⌊2 * (1-c) / unit n⌋ = 2 * middle n - ⌊2 * c / unit n⌋
  rw [hr, hl, Int.floor_intCast, Int.floor_intCast]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical
