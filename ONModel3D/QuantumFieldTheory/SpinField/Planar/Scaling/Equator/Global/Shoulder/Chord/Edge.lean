module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Chord.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Endpoint identities and an affine comparison valid for both
orientations of the shoulder nodes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Chord

open Set

variable {f p : ℝ → ℝ} {d K L t M x y z : ℝ}

theorem line_left (f : ℝ → ℝ) (L t A x y : ℝ) :
    line f L t A x y x = f x + A*t^2/L := by
  rw [line,sub_self,mul_zero,add_zero]

theorem line_right (f : ℝ → ℝ) (L t A : ℝ) (he : x ≠ y) :
    line f L t A x y y = f y + A*(t/2)^2/L := by
  rw [line,slope,div_mul_cancel₀ _ (sub_ne_zero.mpr he.symm)]
  ring

theorem affine_le {a b m n : ℝ} (hx : a ≤ b) (hy : a + m*(y-x) ≤ b + n*(y-x))
    (hz : z ∈ uIcc x y) : a + m*(z-x) ≤ b + n*(z-x) := by
  rcases mem_uIcc.mp hz with h|h <;> rcases le_total m n with hm|hm
  · exact add_le_add hx (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr h.1))
  · linarith only [hy,mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr h.2)]
  · linarith only [hy,mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr h.1)]
  exact add_le_add hx (mul_le_mul_of_nonpos_right hm (sub_nonpos.mpr h.2))

theorem thickness (f : ℝ → ℝ) (hM : 0 ≤ M) (hL : 0 < L) (he : x ≠ y)
    (hz : z ∈ uIcc x y) :
    line f L t M x y z - line f L t (-M) x y z ≤ 2*M*t^2/L := by
  have hb : 0 ≤ M*t^2/L := by positivity
  have hy : line f L t M x y y ≤ line f L t (-M) x y y + 2*M*t^2/L := by
    rw [line_right _ _ _ _ he,line_right _ _ _ _ he]
    ring_nf at hb ⊢
    linarith only [hb]
  rw [sub_le_iff_le_add',line,line,add_right_comm _ (_ * (z-x))]
  refine affine_le ?_ ?_ hz
  · exact le_of_eq (by ring)
  rw [add_right_comm _ (2*M*t^2/L)]
  exact hy
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Chord
end
