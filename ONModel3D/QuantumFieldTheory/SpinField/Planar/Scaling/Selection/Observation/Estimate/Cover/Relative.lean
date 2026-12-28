module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Mask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At distances large enough to reach the second center but small
relative to the large translation radius, the common translation
cancels. Only the size of the relative displacement remains. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover

open Critical

variable {a : Spacing} {R H k m M : ℕ} {x : Fin 2 → Site} {v : Flow 2}
    {X h : ℝ} {z : Site} {j : Fin 3}

theorem relative_bound (a : Spacing) (H : ℕ) (x : Fin 2 → Site)
    (j : Fin 3) (y : Site) :
    |Ward.flow a H (fun i => x i - x 0) j y| ≤ 24 * (a.val * dist (x 1) (x 0)) := by
  have h := flow_bound a H j y (x := fun i => x i - x 0)
    (fun i => mul_le_mul_of_nonneg_left (pair_distance x i) a.property.le)
  norm_num at h
  exact h

theorem pair_flow_bound (a : Spacing) (R H : ℕ) (j : Fin 3) (y : Site)
    (hx : ∀ i, a.val * ‖x i‖ ≤ X) : |pairFlow a R H x j y| ≤ 60*X := by
  have hx₀ := hx 0
  have hx₁ := hx 1
  have hX : 0 ≤ X := (mul_nonneg a.property.le (norm_nonneg _)).trans hx₀
  rw [pairFlow]
  split
  · have h := norm_sub_le (x 1) (x 0)
    rw [← dist_eq_norm] at h
    refine (abs_add_le _ _).trans ?_
    linarith only [hx₀,hx₁,mul_le_mul_of_nonneg_left h a.property.le,
      local_bound a R (x 0) j y,relative_bound a H x j (y-x 0)]
  have h := flow_bound a H j y hx
  push_cast at h
  linarith only [h,hX]

theorem pair_radial (a : Spacing) (R H : ℕ)
    (hx : ∀ i, a.val * ‖x i‖ ≤ X) (i : Fin 2) (j : Fin 3) (z : Site) :
    |radial a (pairFlow a R H x) j (x i + z)| ≤ a.val * ‖z‖ + 61*X := by
  have h := radial_zero a j (x i + z)
  rw [radial,sub_zero] at h
  rw [radial]
  refine (abs_sub _ _).trans ((add_le_add h (pair_flow_bound a R H j _ hx)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (norm_add_le (x i) z) a.property.le,hx i]

theorem mask_pair_far (hv : v x = pairFlow a R H x)
    (hx : ∀ i, a.val * ‖x i‖ ≤ radius a (unpack k).1)
    (hc : (unpack k).2 = .inl j) (hz : z ∈ offsets a m M (unpack k).1) (i : Fin 2) :
    |mask a m M (by decide : 0 < 2) v x i k z| ≤ 62 := by
  apply mask_of_radial _ hc (by norm_num)
  rw [hv]
  refine (pair_radial a R H hx i j z).trans ?_
  linarith only [(offset_bounds hz).1,radius_eq hz]

theorem pair_tight (hi : 8 ≤ pairRadius a h x) (hz : z ∉ box (pairRadius a h x))
    (hr : 32 * ‖z‖ < (wordRadius a h : ℝ)) :
    dist (x 1) (x 0) ≤ 16 * ‖z‖ := by
  have he : (pairRadius a h x:ℝ) < ‖z‖ := lt_of_not_ge (mt mem_box_norm.mpr hz)
  have hu : (8:ℝ) ≤ pairRadius a h x := by exact_mod_cast hi
  have hf : pairRadius a h x = ⌊dist (x 1) (x 0) / 8⌋₊ := by
    have hm : pairRadius a h x < wordRadius a h :=
      (Nat.cast_lt (α := ℝ)).mp (by linarith only [he,hr,hu])
    exact min_eq_right (le_of_not_ge fun h' => hm.not_ge (le_min le_rfl h'))
  have ha := Nat.lt_floor_add_one (dist (x 1) (x 0) / 8)
  rw [← hf] at ha
  linarith only [he,hu,ha]

theorem tight_radial (a : Spacing) (H : ℕ) (i : Fin 2) (j : Fin 3)
    (hd : dist (x 1) (x 0) ≤ 16 * ‖z‖) (hr : 32 * ‖z‖ < (R:ℝ)) :
    |radial a (pairFlow a R H x) j (x i + z)| ≤ 401 * (a.val * ‖z‖) := by
  have he : dist (x 1) (x 0) ≤ (R:ℝ)/2 := by linarith only [hd,hr]
  have hy : ‖x i + z - x 0‖ ≤ 17 * ‖z‖ := by
    rw [show x i + z - x 0 = (x i - x 0) + z by abel]
    exact (norm_add_le _ _).trans (by linarith only [pair_distance x i,hd])
  have ht : x i + z - x 0 ∈ box (R+1) := by
    rw [mem_box_norm,Nat.cast_add,Nat.cast_one]
    linarith only [hy,hr,norm_nonneg z]
  have h := radial_zero a j (x i + z - x 0)
  rw [radial,sub_zero,Pi.sub_apply,Int.cast_sub,mul_sub] at h
  rw [radial,pairFlow,ite_eq_left he,Ward.local_near a ht,← sub_sub]
  refine (abs_sub _ _).trans ((add_le_add h
    (relative_bound a H x j (x i + z - x 0))).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left hd a.property.le,
    mul_le_mul_of_nonneg_left hy a.property.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover
