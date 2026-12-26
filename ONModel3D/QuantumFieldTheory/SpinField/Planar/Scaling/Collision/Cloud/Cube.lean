module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Row.Sum

/-! A uniform probability on the translated lattice cube. Counting
nearby sites in a translated box gives a uniform bound for the mass
of a small ball, independent of the sampled and target centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter QFTInfra.Foundation
open Replica.Free (Dose)
open NonGaussian.Harmonic.Spatial (point unit unit_pos)

variable (n : ℕ) (x : Point 2) (r : ℝ)

def cube : Dose :=
  ∑ i ∈ Ring.cube n x r, Finsupp.single i ((Ring.cube n x r).card : ℝ)⁻¹

theorem cube_apply (i : Site) :
    cube n x r i = if i ∈ Ring.cube n x r then ((Ring.cube n x r).card : ℝ)⁻¹ else 0 := by
  simp only [cube,Finsupp.finsetSum_apply,Finsupp.single_apply,Finset.sum_ite_eq']

theorem cube_support : (cube n x r).support = Ring.cube n x r := by
  ext i
  have hc : 0 < ((Ring.cube n x r).card : ℝ) := Nat.cast_pos.mpr (Ring.cube_card_pos n x r)
  rw [Finsupp.mem_support_iff,cube_apply]
  split
  · exact iff_of_true (inv_pos.mpr hc).ne' ‹_›
  · exact iff_of_false (not_not.mpr rfl) ‹_›

theorem sum_cube (f : Site → ℝ) : sum (cube n x r) f = Ring.avg n x r f := by
  rw [sum,cube_support,Ring.avg,Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [cube_apply,ite_eq_left hi,inv_mul_eq_div]

theorem cube_prob : Prob (cube n x r) := by
  refine ⟨fun i => ?_,(sum_cube n x r _).trans (Ring.avg_const n x r 1)⟩
  rw [Finsupp.zero_apply,cube_apply]
  exact ite_nonneg (by positivity) le_rfl

variable {r} {δ : ℝ}

theorem cube_small (hr : 0 < r) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : Point 2) (y : Site),
      sum (cube n x r) (fun i => if δ ≤ dist (point n i) (point n y) then 0 else 1) ≤
        125 * δ ^ 3 / r ^ 3 := by
  filter_upwards [Ring.cube_card_upper hδ] with n hn x y
  rw [sum_cube]
  refine Ring.avg_le_of_scaled_sum hr (by positivity) ?_
  let U := (Ring.cube n x r).filter fun i => ¬ δ ≤ dist (point n i) (point n y)
  have hd (i : Site) (hi : i ∈ U) : dist (point n y) (point n i) ≤ δ :=
    (dist_comm ..).trans_le (not_le.mp (Finset.mem_filter.mp hi).2).le
  have hc : unit n ^ 3 * U.card ≤ 27 * δ ^ 3 := by
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Ring.card_near_le hδ.le hd))
      (pow_pos (unit_pos n) 3).le).trans ?_
    rw [← Ring.cube_card_box n x δ]
    exact hn x
  rw [div_mul_cancel₀ _ (pow_pos hr 3).ne']
  have he (i : Site) : (if δ ≤ dist (point n i) (point n y) then (0:ℝ) else 1) =
      (if ¬ δ ≤ dist (point n i) (point n y) then 1 else 0) := by rw [ite_not]
  simp_rw [he,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact hc.trans (mul_le_mul_of_nonneg_right (by norm_num) (pow_pos hδ 3).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
end
