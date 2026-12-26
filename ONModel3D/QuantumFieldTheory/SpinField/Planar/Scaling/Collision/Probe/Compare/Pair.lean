module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Compare.Mark

/-! Track the errors in the two-site reading before estimating the
bare link. The four dipoles contribute at most four link units, and
the vacuum term contributes the square of the link. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Collision.Projection (Reading Close probeSites)
open NonGaussian.Harmonic.Spatial (point)

variable {W : Peak.Windows} {n : ℕ} {δ ξ G : ℝ} {F H : Reading} {i j : Site}

private theorem compare_dipole (he : Close W n δ ξ F H) (hi : i ∈ probeSites W n)
    (hj : j ∈ probeSites W n) (hij : δ ≤ dist (point n i) (point n j)) (c d : Bool) :
    |dipole (F-H) i j c d| ≤ ξ := by
  rw [dipole, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), div_le_iff₀ zero_lt_two, mul_two]
  exact (abs_add_le _ _).trans (add_le_add
    (he _ _ (dipole_sites hi hj hij c d) (by simp))
    (he _ _ (dipole_sites hj hi (hij.trans_eq (dist_comm _ _)) d c) (by simp)))

private theorem pair_error {A B C D : ℝ} (hG : 0 ≤ G) (ha : |A| ≤ 2 * (2 * ξ))
    (hb : |B| ≤ 2 * ξ) (hc : |C| ≤ 2 * (2 * ξ)) (hd : |D| ≤ ξ) :
    |A/4 + B/2/2 - 2*G*(C/2) + G^2*D| ≤ (2 + 4*G + G^2) * ξ := by
  have hξ := (abs_nonneg D).trans hd
  rw [show A/4 + B/2/2 - 2*G*(C/2) + G^2*D = (A+B)/4 - G*C + G^2*D by ring]
  have h₁ : |(A+B)/4| ≤ 2 * ξ := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    linarith only [ha, hb, hξ, abs_add_le A B]
  have h₂ : |G*C| ≤ G * (2 * (2 * ξ)) := by
    rw [abs_mul, abs_of_nonneg hG]
    exact mul_le_mul_of_nonneg_left hc hG
  have h₃ : |G^2*D| ≤ G^2 * ξ := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)
  refine ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h₁ h₂)) h₃)).trans_eq ?_
  ring

theorem compare_pair (he : Close W n δ ξ F H) (hi : i ∈ probeSites W n)
    (hj : j ∈ probeSites W n) (hij : δ ≤ dist (point n i) (point n j)) (hG : 0 ≤ G) :
    |pair G F i j - pair G H i j| ≤ (2 + 4*G + G^2) * ξ := by
  have hd := compare_dipole he hi hj hij
  rw [← pairMap_apply, ← pairMap_apply, ← map_sub, pairMap_apply, pair]
  refine pair_error hG ?_ ?_ ?_ ?_
  · exact abs_sum_bool fun c => abs_sum_bool fun d => he _ _ (pair_sites hi hj hij c d) (by simp)
  · rw [two_mul]
    exact (abs_add_le _ _).trans (add_le_add (he _ _ (double_sites hi hj hij) (by simp))
      (he _ _ (double_sites hj hi (hij.trans_eq (dist_comm _ _))) (by simp)))
  · have h₁ := (abs_add_le _ _).trans (add_le_add (hd true true) (hd false false))
    have h₂ := (abs_sub _ _).trans (add_le_add h₁ (hd true false))
    exact ((abs_sub _ _).trans (add_le_add h₂ (hd false true))).trans_eq (by ring)
  exact he [] [] ⟨by simp, by simp, by simp⟩ (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
