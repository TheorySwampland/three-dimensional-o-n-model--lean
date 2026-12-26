module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Definition
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Radial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! Inversion reverses the dilation of the source. The two factors
of volume cancel the dimensional part of the Kelvin weight. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical Critical.Interaction Collision

theorem inverted_rescale {δ : ℝ} {B C E : Source} (t : Spacing)
    (hb : Inverted δ B C) (he : Inverted δ (rescale t B) E) :
    E = (t.val ^ (2*δ)) • rescale ⟨t.val⁻¹,inv_pos.mpr t.property⟩ C := by
  funext i
  apply SchwartzMap.ext
  intro x
  change E i x = t.val ^ (2*δ) * ((t.val⁻¹)^3 * C i (t.val⁻¹ • x))
  rw [he i x,hb i _]
  by_cases hx : x = 0
  · simp [hx]
  have ht : 0 < t.val := t.property
  have hr := radius_pos hx
  have hi : radius (t.val⁻¹ • x) = t.val⁻¹ * radius x :=
    OrderedPhase.Flat.radius_smul (inv_nonneg.mpr ht.le) x
  have hp : (radius (t.val⁻¹ • x)^2)⁻¹ • (t.val⁻¹ • x) =
      t.val • ((radius x ^ 2)⁻¹ • x) := by
    rw [hi,smul_smul,smul_smul]
    congr 1
    field_simp
  rw [ite_eq_right hx,ite_eq_right (smul_ne_zero (inv_ne_zero ht.ne') hx),
    rescale_apply,hp,hi,Real.mul_rpow (inv_nonneg.mpr ht.le) hr.le,Real.inv_rpow ht.le]
  have hw : t.val ^ (2*δ-6) = t.val ^ (2*δ) / t.val ^ (6:ℕ) := by
    rw [Real.rpow_sub ht,← Real.rpow_natCast]
    norm_num
  rw [hw]
  have := Real.rpow_pos_of_pos ht (2*δ)
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
