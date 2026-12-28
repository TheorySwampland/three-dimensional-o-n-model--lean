module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Timing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The divergence mask loses at most one inverse distance. The tensor
mask has unit size and can be nonzero only on the inner and outer
boundary layers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover

open Critical

variable {a : Spacing} {n m H M k : ℕ} {x : Fin n → Site} {i : Fin n}
    {j l : Fin 3} {z : Site} {v : Flow n} {X : ℝ}

theorem mask_vector (hn : 0 < n) (hv : v x = Ward.flow a H x)
    (hx : ∀ i, a.val * ‖x i‖ ≤ X) (hc : (unpack k).2 = .inl j)
    (hz : z ∈ offsets a m M (unpack k).1) (i : Fin n) :
    |mask a m M hn v x i k z| ≤ 1 + (1+12*n)*X / radius a (unpack k).1 := by
  have ha : 0 < a.val := a.property
  have hX : 0 ≤ X := (mul_nonneg ha.le (norm_nonneg _)).trans (hx i)
  have hr : 0 < radius a (unpack k).1 := ha.trans_le (le_max_left _ _)
  rw [mask]
  split
  · rw [hc,term,length,abs_div,abs_of_pos hr,abs_mul,abs_of_nonneg (cut_bounds ..).1]
    refine (div_le_div_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _)
      (cut_bounds ..).2).trans (radial_bound hv hx i j z)) hr.le).trans ?_
    have ht := (offset_bounds hz).1.trans (le_max_right a.val (Real.exp (unpack k).1))
    rw [add_div]
    exact add_le_add ((div_le_one hr).mpr ht) le_rfl
  rw [abs_zero]
  positivity

theorem mask_far (hn : 0 < n) (hv : v x = Ward.flow a H x)
    (hx : ∀ i, a.val * ‖x i‖ ≤ radius a (unpack k).1)
    (hc : (unpack k).2 = .inl j) (hz : z ∈ offsets a m M (unpack k).1) (i : Fin n) :
    |mask a m M hn v x i k z| ≤ 2+12*n := by
  have hr : 0 < radius a (unpack k).1 := lt_of_lt_of_le a.property (le_max_left ..)
  refine (mask_vector hn hv hx hc hz i).trans_eq ?_
  rw [mul_div_cancel_right₀ _ hr.ne']
  ring

theorem Layout.mask_tensor (p : Layout m H M x) (hn : 0 < n)
    (hv : Plateau a H x (v x)) (hf : ∀ y, y ∉ box (M-2) → ∀ j, v x j y = 0)
    (hc : (unpack k).2 = .inr (l,j)) (i : Fin n) (z : Site) :
    |mask a m M hn v x i k z| ≤ 1 := by
  rw [mask]
  split
  · rw [hc,term,length,abs_div,abs_of_pos (by norm_num : 0 < (4:ℝ))]
    exact (div_le_one (by norm_num : 0 < (4:ℝ))).mpr (p.edge_bound hv hf l j _)
  norm_num

theorem Layout.mask_boundary (p : Layout m H M x) (hn : 0 < n)
    (hc : (unpack k).2 = .inr (l,j)) (hm : mask a m M hn v x i k z ≠ 0) :
    z ∈ box (2*m+1) ∨ (M:ℝ)/2 ≤ ‖z‖ := by
  have h := mask_nonzero hn hm
  rw [mask,ite_eq_left h,hc,term] at hm
  have hs := p.edge_support a (v x) hn (left_ne_zero_of_mul
    (show edge a (cut m M x) (v x) l j (x i + z) * (length a (unpack k).1 (.inr (l,j)))⁻¹ ≠ 0
      by rwa [← div_eq_mul_inv]))
  rwa [h,add_sub_cancel_left] at hs

theorem Layout.mask_near_le (p : Layout m H M x) (hn : 0 < n)
    (hv : Plateau a H x (v x)) (hz : z ∈ offsets a m M (unpack k).1)
    (hy : z ∈ box H) (i : Fin n) :
    |mask a m M hn v x i k z| ≤ 1 := by
  rw [p.mask_near hv hn i k hy,abs_div,abs_of_pos (length_pos ..)]
  exact (div_le_one (length_pos ..)).mpr (model_bound hz _)

theorem mask_of_radial (hn : 0 < n) (hc : (unpack k).2 = .inl j) (hx : 0 ≤ X)
    (hr : |radial a (v x) j (x i + z)| ≤ X * radius a (unpack k).1) :
    |mask a m M hn v x i k z| ≤ X := by
  have h : 0 < radius a (unpack k).1 := lt_of_lt_of_le a.property (le_max_left ..)
  rw [mask]
  split
  · rw [hc,term,length,abs_div,abs_of_pos h,abs_mul,abs_of_nonneg (cut_bounds ..).1]
    exact (div_le_iff₀ h).mpr ((mul_le_of_le_one_left (abs_nonneg _) (cut_bounds ..).2).trans hr)
  rwa [abs_zero]

theorem Sizes.tensor_radii {s h : ℝ} (u : Sizes a s h m)
    (p : Layout m H (horizon a s) x) (hn : 0 < n)
    (hz : z ∈ offsets a m (horizon a s) (unpack k).1)
    (hc : (unpack k).2 = .inr (l,j)) (hm : mask a m (horizon a s) hn v x i k z ≠ 0) :
    Real.exp (unpack k).1 ≤ 9 * s^2 ∨ 16 / s^2 ≤ Real.exp (unpack k).1 := by
  have ha : 0 < a.val := a.property
  rcases p.mask_boundary hn hc hm with hb|hb
  · have h := mem_box_norm.mp hb
    push_cast at h
    have ht : (8:ℝ) ≤ m := by exact_mod_cast u.cells
    have hd : ‖z‖ ≤ 3*(m:ℝ) := by linarith only [h,ht]
    left
    refine ((offset_bounds hz).2.le.trans (mul_le_mul_of_nonneg_right
      Real.exp_one_lt_three.le (by positivity))).trans ?_
    linarith only [u.high,mul_le_mul_of_nonneg_left hd ha.le]
  right
  refine le_trans ?_ (offset_bounds hz).1
  linarith only [u.horizon_bounds.1,mul_le_mul_of_nonneg_left hb ha.le,
    show (32:ℝ)/s^2 = 2 * (16/s^2) by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover
