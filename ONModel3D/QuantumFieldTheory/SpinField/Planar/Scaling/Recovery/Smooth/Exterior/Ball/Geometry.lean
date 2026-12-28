module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Transformation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines
import UniqueCFT.Conformal.LowOrderInversion

/-!
# A pole in the separating annulus

Normalize the outer radius to one. Put the pole at distance t from
the center when the inner radius is t². Inversion puts the exterior
in the radius-four ball around zero and the interior in the
radius-four ball around a point of norm 1/t.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball

open QFTInfra.Foundation
open Current.Multiple (norm_le_radius radius_le_norm)
open UniqueCFT.Kelvin (inv)

variable {t r s : ℝ} {x : Point 2}

def pole (t : ℝ) : Point 2 := Pi.single 0 t

theorem norm_pole (ht : 0 < t) : ‖pole t‖ = t := by
  rw [pole,Pi.norm_single,Real.norm_eq_abs,abs_of_pos ht]

theorem radius_pole (ht : 0 < t) : radius (pole t) = t := by
  simp [pole,radius,Pi.single_apply,Real.sqrt_sq ht.le]

theorem center_distance (ht : 0 < t) : ‖inv (pole t)‖ = t⁻¹ := by
  change ‖(radius (pole t) ^ 2)⁻¹ • pole t‖ = t⁻¹
  rw [norm_smul,norm_pole ht,radius_pole ht,Real.norm_eq_abs,abs_of_pos (by positivity)]
  field_simp

theorem inner_image (ht : 0 < t) (hu : t ≤ 1/2) (hx : ‖x - pole t‖ ≤ t^2) :
    x ≠ 0 ∧ inv x ∈ Metric.closedBall (inv (pole t)) 4 := by
  have h₁ := norm_sub_norm_le (pole t) x
  rw [norm_pole ht,norm_sub_rev] at h₁
  have h₂ : t/2 ≤ ‖x‖ := by nlinarith only [h₁,hx,mul_le_mul_of_nonneg_left hu ht.le]
  have hx' := norm_pos_iff.mp ((half_pos ht).trans_le h₂)
  have ht' := norm_pos_iff.mp (ht.trans_eq (norm_pole ht).symm)
  have hh : radius (inv x - inv (pole t)) =
      radius (x - pole t) / (radius x * radius (pole t)) :=
    UniqueCFT.radius_sub_inversion hx' ht'
  refine ⟨hx',?_⟩
  rw [Metric.mem_closedBall,dist_eq_norm]
  refine (norm_le_radius _).trans (hh.trans_le ?_)
  have h₃ := h₂.trans (norm_le_radius x)
  rw [radius_pole ht,div_le_iff₀ (mul_pos ((half_pos ht).trans_le h₃) ht)]
  exact (radius_le_norm _).trans ((mul_le_mul_of_nonneg_left hx (by norm_num :
    (0:ℝ) ≤ 2)).trans (by nlinarith only [mul_le_mul_of_nonneg_right h₃ ht.le]))

theorem outer_image (hx : 1/2 ≤ ‖x‖) :
    x ≠ 0 ∧ inv x ∈ Metric.closedBall (0 : Point 2) 4 := by
  have h₁ := hx.trans (norm_le_radius x)
  have hx' := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hx)
  have h₂ : radius (inv x) = (radius x)⁻¹ := UniqueCFT.Kelvin.radius_inv hx'
  refine ⟨hx',?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  refine (norm_le_radius _).trans (h₂.trans_le ?_)
  rw [inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) h₁)]
  linarith only [h₁]

theorem core_image (hs : 0 < s) (ht : 0 < t) (hu : t ≤ 1/2) (he : t^2 = r/s)
    (x : Point 2) (hx : x ∈ core r) :
    shift s⁻¹ (pole t) x ≠ 0 ∧
    inv (shift s⁻¹ (pole t) x) ∈ Metric.closedBall (inv (pole t)) 4 := by
  apply inner_image ht hu
  rw [shift,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),
    he,← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right hx hs.le

theorem outside_image (hs : 0 < s) (ht : 0 < t) (hu : t ≤ 1/2)
    (x : Point 2) (hx : x ∈ outside s) :
    shift s⁻¹ (pole t) x ≠ 0 ∧
    inv (shift s⁻¹ (pole t) x) ∈ Metric.closedBall (0 : Point 2) 4 := by
  apply outer_image
  have h' := norm_sub_norm_le (s⁻¹ • x) (-(pole t))
  rw [sub_neg_eq_add,norm_neg,norm_pole ht,
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),← div_eq_inv_mul] at h'
  change 1/2 ≤ ‖s⁻¹ • x + pole t‖
  linarith only [h',hu,(one_le_div hs).mpr (show s ≤ ‖x‖ from hx)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball
end
