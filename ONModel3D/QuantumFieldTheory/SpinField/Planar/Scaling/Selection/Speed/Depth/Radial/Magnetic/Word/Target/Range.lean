module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Radix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Bound

/-! Relate the exact short normalization to the integer spacing
and place all true point readings inside the common survey cubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target

open Critical Network Network.Diagram Cut
open Magnetic.Word.Geometry (site unit loc scene Accurate Fine Allowed Ready)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Stress (position)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {s : Shape} {B L j : ℕ} {R τ : Spacing} {T A δ : ℝ} {X : Data s}
    {κ : Type} {F : Flow.Frame κ} {u : Atom s}

open Survey (span core)
open Stress.Fixed.Construction.Mesh.Root.Block (width_pos)
open Real

theorem span_lower (m g : ℕ) {H : ℕ} (hh : 40 ≤ H) (a : Signal.Mark) (L : ℕ) :
    10*width L ≤ span m g H a L :=
  (Nat.mul_le_mul_right _ ((by omega : 10 ≤ H/4).trans
    (Nat.le_mul_of_pos_right _ (width_pos (Survey.blocks m g H a))))).trans
      (Nat.le_add_right ..)

theorem short_error (hτ : τ.val ≤ 1) (h : Accurate R T δ B X u) :
    0 ≤ Short.size τ B X u - (spacing T).val / (Short.mesh R τ T B X u).val ∧
    Short.size τ B X u - (spacing T).val / (Short.mesh R τ T B X u).val ≤ δ * unit B X u := by
  have ha := sub_nonneg.mpr h.upper
  have hb := h.error
  cases u with
  | inl i => exact ⟨ha,hb⟩
  | inr p =>
    obtain ⟨i,m,z,k⟩ := p
    let a : Atom s := .inr (i,m,z,k)
    have he : (spacing T).val / (Short.mesh R τ T B X a).val =
        Magnetic.Word.Geometry.width R T B X a * τ.val := by
      change (spacing T).val / (τ.val⁻¹ * (Cut.Lattice.atMark R T B X i m).val) =
        ((spacing T).val / (Cut.Lattice.atMark R T B X i m).val) * τ.val
      rw [div_mul_eq_div_div,div_inv_eq_mul,mul_div_right_comm]
    rw [he]
    change 0 ≤ unit B X a * τ.val - Magnetic.Word.Geometry.width R T B X a * τ.val ∧
      unit B X a * τ.val - Magnetic.Word.Geometry.width R T B X a * τ.val ≤ δ * unit B X a
    rw [← sub_mul]
    exact ⟨mul_nonneg ha τ.property.le,(mul_le_of_le_one_right ha hτ).trans hb⟩

theorem ratio_error {a : Spacing} (hτ : τ.val ≤ 1)
    (h : Accurate R T δ B X u) (he : δ * unit B X u ≤ a.val)
    (hw : (spacing T).val * width L = a.val) :
    |((Short.mesh R τ T B X u).val)⁻¹ / width L -
      (⌊Short.size τ B X u / a.val⌋₊:ℝ)| ≤ 1 := by
  let r := Short.size τ B X u / a.val
  have h₀ := short_error hτ h
  have hp : 0 < r := div_pos (lt_of_lt_of_le
    (div_pos (spacing T).property (Short.mesh R τ T B X u).property)
    (sub_nonneg.mp h₀.1)) a.property
  have ha : (spacing T).val / (Short.mesh R τ T B X u).val / a.val =
      (Short.mesh R τ T B X u).val⁻¹ / width L := by
    rw [← hw,div_mul_eq_div_div,div_right_comm _ _ (spacing T).val,
      div_self (spacing T).property.ne',one_div]
  rw [← ha]
  have hc := div_le_div_of_nonneg_right h₀.1 a.property.le
  have hd := div_le_div_of_nonneg_right (h₀.2.trans he) a.property.le
  rw [zero_div,sub_div] at hc
  rw [sub_div,div_self a.property.ne'] at hd
  have hr := Nat.floor_le hp.le
  have ht := Nat.lt_floor_add_one r
  unfold r at hr ht
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target
end
