module

public import ONModel3D.StatisticalMechanics.Susceptibility.Plate.Cost

/-! Around a shallow site the entire translated cube of radius d stays in
the support of its band. Counting its mass against the two profile factors
gives the required local lower bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Plate

open Finset
open QuantumFieldTheory.SpinField
open NonGaussian.Bridge.Prediction (Side)
open Planar.IntegerCharge.Growth.Stop (depth)
open Planar.Scaling.Endpoint (layer)

variable {R d : ℕ} {x z : Site} {e : Side}

theorem profile_lower (hx : x ∈ box R) (he : depth R e x = d) (hd : 0 < d)
    (hs : 80*d < R) (hz : z ∈ box d) :
    1 / (3 * (R:ℝ)^2 * d) ≤ profile R (x+z) := by
  have h : depth R e (x+z) ≤ 2*d := (depth_add R e x hz).trans (by omega)
  have h1 : (depth R e (x+z) : ℝ) + 1 ≤ 3 * d := by
    exact_mod_cast (show depth R e (x+z) + 1 ≤ 3 * d by omega)
  have hr : 0 < R := by omega
  refine le_trans ?_ (band_le e (add_mem hx hz (by omega)))
  rw [band, ite_eq_left (show 4 * depth R e (x+z) ≤ R by omega)]
  refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
  exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg (R:ℝ))).trans_eq (by ring)

theorem weight_nonneg (R : ℕ) (x : Site) : 0 ≤ Mask.weight R (profile R) x :=
  mul_nonneg (profile_nonneg _ _) (sum_nonneg fun _ _ =>
    mul_nonneg (profile_nonneg _ _) (G_nonneg _))

theorem translated (hx : x ∈ box R) (hd : d ≤ R) :
    (∑ z ∈ box d, profile R x * (profile R (x+z) * Mask.G z)) ≤
      Mask.weight R (profile R) x := by
  have hsub : (box d).image (x + ·) ⊆ box (2*R) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact add_mem hx hz hd
  rw [Mask.weight, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (profile_nonneg _ _)
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hsub fun y _ _ =>
    mul_nonneg (profile_nonneg R y) (G_nonneg (y-x)))
  rw [sum_image fun _ _ _ _ h => add_left_cancel h]
  simp only [add_sub_cancel_left]

theorem local_bound (hx : x ∈ box R) (he : depth R e x = d) (hd : 0 < d)
    (hs : 80*d < R) :
    Moment.X d / ((R:ℝ)^4 * (d:ℝ)^2) ≤ 9 * Mask.weight R (profile R) x := by
  have hr : 0 < R := by omega
  let b := 1 / (3 * (R:ℝ)^2 * d)
  have hb : 0 ≤ b := by unfold b; positivity
  have hx' : b ≤ profile R x := by
    have h0 : (0 : Site) ∈ box d := Critical.mem_box_norm.mpr (by simp)
    simpa only [add_zero] using profile_lower hx he hd hs h0
  calc
    _ = 9 * ∑ z ∈ box d, b * (b * Mask.G z) := by
      rw [← mul_sum, ← mul_sum]
      change Moment.X d / _ = 9 * (b * (b * Moment.X d))
      unfold b
      field_simp
      ring
    _ ≤ 9 * ∑ z ∈ box d, profile R x * (profile R (x+z) * Mask.G z) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun z hz =>
        mul_le_mul hx' (mul_le_mul_of_nonneg_right (profile_lower hx he hd hs hz) (G_nonneg z))
          (mul_nonneg hb (G_nonneg z)) (profile_nonneg _ _)) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (translated hx (by omega)) (by norm_num)

theorem shallow (e : Side) (hx : x ∈ box R) :
    let d := layer R e x + 1
    80*d < R → Moment.X d / ((R:ℝ)^4 * (d:ℝ)^2) ≤ 9 * Mask.weight R (profile R) x :=
  local_bound hx (depth_eq e hx) (Nat.succ_pos _)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Plate
end
