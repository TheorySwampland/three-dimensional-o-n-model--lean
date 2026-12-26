module

public import ONModel3D.StatisticalMechanics.Susceptibility.Plate.Geometry
import Mathlib.NumberTheory.Harmonic.Bounds

/-! The reciprocal distance profile on one band costs one harmonic sum,
independent of the area of the stopping plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Plate

open Finset
open QuantumFieldTheory.SpinField
open NonGaussian.Bridge.Prediction (Side)
open Planar.IntegerCharge.Growth.Stop (depth)

variable {R : ℕ}

/-- The field of one face, cut off a quarter of the box radius away. -/
def band (R : ℕ) (e : Side) (x : Site) : ℝ :=
  if 4 * depth R e x ≤ R then 1 / ((R:ℝ)^2 * ((depth R e x:ℝ) + 1)) else 0

/-- The sum on all six faces, restricted to the larger cube. -/
def profile (R : ℕ) (x : Site) : ℝ :=
  if x ∈ box (2*R) then ∑ e : Side, band R e x else 0

theorem band_nonneg (R : ℕ) (e : Side) (x : Site) : 0 ≤ band R e x :=
  ite_nonneg (by positivity) le_rfl

theorem profile_nonneg (R : ℕ) : 0 ≤ profile R :=
  fun x => ite_nonneg (sum_nonneg fun e _ => band_nonneg R e x) le_rfl

theorem band_le (e : Side) {x : Site} (hx : x ∈ box (2*R)) :
    band R e x ≤ profile R x := by
  rw [profile, ite_eq_left hx]
  exact single_le_sum (fun d _ => band_nonneg R d x) (mem_univ e)

theorem card_le (hR : 0 < R) (e : Side) (k : ℕ) :
    (((box (2*R)).filter fun x => depth R e x = k).card : ℝ) ≤ 50 * (R:ℝ)^2 := by
  have h := (depth_card R e k).trans
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (show 4*R+1 ≤ 5*R by omega) 2))
  refine (Nat.cast_le.mpr h).trans_eq ?_
  push_cast
  ring

theorem band_mass (hR : 0 < R) (e : Side) :
    ∑ x ∈ box (2*R), band R e x ≤ 50 * (1 + Real.log R) := by
  let D := (box (2*R)).filter fun x => 4 * depth R e x ≤ R
  have hd : ∀ x ∈ D, depth R e x ∈ range R := by
    intro x hx
    have h := (mem_filter.mp hx).2
    exact mem_range.mpr (by omega)
  have hm : ∑ x ∈ box (2*R), band R e x = ∑ x ∈ D, 1 / ((R:ℝ)^2 * ((depth R e x:ℝ) + 1)) := by
    simp only [D, sum_filter, band]
  rw [hm, ← sum_fiberwise_of_maps_to hd]
  have hsum : ∑ k ∈ range R, ((k:ℝ)+1)⁻¹ ≤ 1 + Real.log R := by
    have h := harmonic_le_one_add_log R
    rw [harmonic] at h
    push_cast at h
    exact h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 50))
  rw [Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [sum_congr rfl (g := fun _ => 1 / ((R:ℝ)^2 * ((k:ℝ)+1)))
    (fun x hx => by rw [(mem_filter.mp hx).2]), sum_const, nsmul_eq_mul]
  have hsub : (D.filter fun x => depth R e x = k) ⊆
      ((box (2*R)).filter fun x => depth R e x = k) :=
    filter_subset_filter _ (filter_subset _ _)
  refine (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card hsub)).trans (card_le hR e k)) (by positivity)).trans_eq ?_
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  field_simp

theorem profile_mass (hR : 0 < R) :
    ∑ x ∈ box (2*R), profile R x ≤ 300 * (1 + Real.log R) := by
  rw [sum_congr rfl (g := fun x => ∑ e : Side, band R e x)
    (fun x hx => by rw [profile, ite_eq_left hx]), sum_comm]
  refine (sum_le_sum fun e _ => band_mass hR e).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, show Fintype.card Side = 6 by decide]
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Plate
end
