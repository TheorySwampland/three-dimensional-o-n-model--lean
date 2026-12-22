module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Angle.Sector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The spherical cap bound for the multiplicity estimate in
`non-gaussianity/sectorstep/angle.md`. Sweep a cap through a thickness
equal to its chord radius to bound its area by ball volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Angle

open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace

variable {L r R : ℝ} {S : Set Direction}

/-- A radial sweep of thickness r has volume at least L²r times area. -/
theorem sector_lower (z : Space) (hL : 0 < L) (hr : 0 < r) (hS : MeasurableSet S) :
    area.real S * (L ^ 2 * r) ≤ volume.real (sector z L (L+r) S) := by
  rw [volume_sector z hL (by linarith) hS]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  linarith only [show 0 ≤ L * r ^ 2 by positivity, show 0 ≤ r ^ 3 by positivity]

/-- The slightly enlarged radial interval used after packing the small balls. -/
theorem sector_upper (z : Space) (hr : 0 < r) (hrL : r < L) (hS : MeasurableSet S) :
    volume.real (sector z (L-r) (L+2*r) S) ≤ area.real S * (27 * L ^ 2 * r) := by
  rw [volume_sector z (by linarith) (by linarith) hS]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  have hL := hr.trans hrL
  have h₁ : L * r ^ 2 ≤ L ^ 2 * r := by
    simpa only [sq, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_right hrL.le (mul_pos hL hr).le
  have h₂ : r ^ 3 ≤ L ^ 2 * r := by rw [pow_succ]; gcongr
  linarith only [h₁, h₂, show 0 ≤ L ^ 2 * r by positivity]

/-- A cap on the radius L sphere, measured at the unit sphere.
Its ambient center need not lie exactly on that sphere. -/
def cap (L : ℝ) (z : Space) (R : ℝ) : Set Direction :=
  {u | dist (L • (u : Space)) z < R}

theorem measurableSet_cap (L : ℝ) (z : Space) (R : ℝ) : MeasurableSet (cap L z R) := by
  have hc : Continuous (fun u : Direction => L • (u : Space)) :=
    (continuous_subtypeVal : Continuous (Subtype.val : Direction → Space)).const_smul L
  exact (isOpen_lt (hc.dist continuous_const) continuous_const).measurableSet

theorem dist_radial (t L : ℝ) (u : Direction) :
    dist (t • (u : Space)) (L • (u : Space)) = |t-L| := by
  rw [dist_eq_norm_sub, ← sub_smul, norm_smul, norm_direction, mul_one, Real.norm_eq_abs]

theorem sector_cap_subset (z : Space) (L R : ℝ) :
    sector 0 L (L+R) (cap L z R) ⊆ ball z (2*R) := by
  rintro x ⟨u, hu, t, ht, he⟩
  rw [sub_zero] at he
  rw [mem_ball, he]
  refine (dist_triangle _ (L • (u : Space)) _).trans_lt ?_
  rw [dist_radial, abs_of_nonneg (sub_nonneg.mpr ht.1)]
  exact (add_lt_add (sub_lt_iff_lt_add'.mpr ht.2) hu).trans_eq (two_mul R).symm

/-- The area scales quadratically in the chord radius, uniformly even for
caps large enough to contain the whole sphere. -/
theorem area_cap (z : Space) (hL : 0 < L) (hR : 0 < R) :
    area.real (cap L z R) * L ^ 2 ≤ 8 * R ^ 2 * unitVolume := by
  have h := (sector_lower 0 hL hR (measurableSet_cap L z R)).trans
    (measureReal_mono (sector_cap_subset z L R) measure_ball_lt_top.ne)
  rw [volume_ball z (by positivity)] at h
  apply le_of_mul_le_mul_right _ hR
  linarith only [h]

/-- All points in this tube lie in one enlarged radial sector. -/
theorem tube_subset (y z : Space) (hr : 0 < r) (hrL : r < L) (hrR : 3 * r ≤ R)
    {x w : Space} (hw : dist w y ∈ Ico L (L+r)) (hwz : dist w z ≤ R)
    (hx : x ∈ ball w r) :
    x ∈ sector y (L-r) (L+2*r) (cap L (z-y) (2*R)) := by
  rw [mem_ball] at hx
  have ht : dist x y ∈ Ico (L-r) (L+2*r) := by
    constructor
    · linarith only [dist_triangle w x y, dist_comm x w, hw.1, hx]
    · linarith only [dist_triangle x w y, hw.2, hx]
  have ht₀ : 0 < dist x y := (sub_pos.mpr hrL).trans_le ht.1
  have hxy : ‖x-y‖ = dist x y := (dist_eq_norm_sub x y).symm
  let u : Direction := ⟨(dist x y)⁻¹ • (x-y), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hxy, inv_mul_cancel₀ ht₀.ne'])⟩
  have he : x-y = dist x y • (u : Space) := (smul_inv_smul₀ ht₀.ne' _).symm
  refine ⟨u, ?_, dist x y, ht, he⟩
  change dist (L • (u : Space)) (z-y) < 2*R
  refine (dist_triangle _ (x-y) _).trans_lt ?_
  have hd : dist (L • (u : Space)) (x-y) ≤ 2*r := by
    rw [he, dist_radial]
    exact abs_le.mpr ⟨by linarith only [ht.2], by linarith only [ht.1,hr]⟩
  rw [dist_sub_right]
  linarith only [hd, dist_triangle x w z, hx, hwz, hrR]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Angle
end
