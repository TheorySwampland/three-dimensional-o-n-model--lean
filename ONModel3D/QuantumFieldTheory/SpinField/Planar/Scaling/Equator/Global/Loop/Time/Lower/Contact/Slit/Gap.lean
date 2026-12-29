module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Slit.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Slit.Shift.Repeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Horizontal translates of the curved slit remain separated. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit

open Finset StatisticalMechanics UniqueCFT.Entropy.Sweep
open Arm.Opening.Guard (spot spot_le)
open Arm.Opening.Guard.Shift (mem_shift)

variable {ω : Circle × ℂ} {W : Finset Site} {τ w r : ℝ}

private def transverse (f : Curve) (r : ℝ) (z : ℂ) := z.re - f.line r z.im

private theorem transverse_lip (f : Curve) (hr : 0 < r) (x y : ℂ) :
    |transverse f r x - transverse f r y| ≤ (5/4)*‖x-y‖ := by
  have hx := Complex.abs_re_le_norm (x-y)
  have hy := Complex.abs_im_le_norm (x-y)
  rw [Complex.sub_re] at hx
  rw [Complex.sub_im] at hy
  unfold transverse
  rw [show x.re - f.line r x.im - (y.re - f.line r y.im) =
    (x.re-y.re) - (f.line r x.im-f.line r y.im) by ring]
  exact (abs_sub _ _).trans (by linarith only [hx,hy,f.line_lip hr x.im y.im])

private theorem translate_error (f : Curve) (hr : 0 < r) {x y : ℂ} {b : ℝ}
    (h : ‖x-y-(b:ℂ)‖ ≤ 1) :
    |transverse f r x - transverse f r y - b| ≤ 5/4 := by
  have he : transverse f r (y+(b:ℂ)) = transverse f r y+b := by
    simp only [transverse,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero]
    ring
  have hb := transverse_lip f hr x (y+(b:ℂ))
  rw [he,← sub_sub,← sub_sub] at hb
  exact hb.trans (by linarith only [h])

theorem column_gap (f : Curve) {u : ℕ → Site} (hτ : 0 < τ) (hr : 32 ≤ τ*r)
    (hw : w ≤ τ/8) (h₀ : 0 < r)
    (hu : ∀ i x, ‖spot ω (x + u i) - spot ω x - ((i*(τ*r) : ℝ) : ℂ)‖ ≤ 1)
    (hW : ∀ x ∈ W, spot ω x ∈ Column f w r) {i j : ℕ} (hij : i ≠ j)
    {x y : Site} (hx : x ∈ move (u i) W) (hy : y ∈ move (u j) W) :
    τ/4*r ≤ ‖x - y‖ := by
  have h₁ := translate_error f h₀ (hu i (x-u i))
  have h₂ := translate_error f h₀ (hu j (y-u j))
  rw [sub_add_cancel] at h₁ h₂
  have h₃ := (transverse_lip f h₀ (spot ω x) (spot ω y)).trans
    (mul_le_mul_of_nonneg_left (spot_le ω x y) (by norm_num))
  have h₄ : |transverse f r (spot ω (x-u i))| ≤ w*r := (hW _ (mem_shift.mp hx)).1
  have h₅ : |transverse f r (spot ω (y-u j))| ≤ w*r := (hW _ (mem_shift.mp hy)).1
  rw [abs_le] at h₁ h₂ h₃ h₄ h₅
  have h₆ : |(i:ℝ)*(τ*r) - (j:ℝ)*(τ*r)| ≤ (5/2)*‖x-y‖ + 5/2 + 2*(w*r) :=
    abs_le.mpr ⟨by linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2],
      by linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2]⟩
  rw [← sub_mul,abs_mul,abs_of_pos (mul_pos hτ h₀)] at h₆
  have hd : (1:ℝ) ≤ |(i:ℝ)-j| := by
    have h : (i:ℤ) - j ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hij)
    exact_mod_cast Int.one_le_abs h
  have hd' := mul_le_mul_of_nonneg_right hd (mul_pos hτ h₀).le
  have hw' := mul_le_mul_of_nonneg_right hw h₀.le
  linarith only [h₆,hd',hw',hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit
end
