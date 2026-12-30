module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Direction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Expand the last change of a chain, keeping every unchanged suffix
at its full decay rate. Only an exponentially small error pays the
uniform bound of the input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm

open Finset Filter Real

variable {q r D X Y η : ℝ} {n : ℕ} {W : ℕ → ℕ → ℝ}

structure Segment (q r D X Y η : ℝ) (n : ℕ) (W : ℕ → ℕ → ℝ) : Prop where
  initial : ∀ m ≤ n, W 0 m ≤ q^m * X + η * D^m * Y
  split : ∀ j m, j+1+m ≤ n →
    W (j+1) m ≤ W j (m+1) + (r-q) * q^m * W j 0 + η * D^(j+1+m) * Y

private theorem error_step (hq : 0 ≤ q) (hr : q ≤ r) (hr' : r ≤ 1)
    (hD : 1 ≤ D) (hη : 0 ≤ η) (hY : 0 ≤ Y) (j m : ℕ) :
    η * D^(m+1) * (3*D)^j * Y +
      (r-q) * q^m * (η * (3*D)^j * Y) + η * D^(j+1+m) * Y ≤
    η * D^m * (3*D)^(j+1) * Y := by
  have hd : 0 ≤ D := zero_le_one.trans hD
  have hl : (r-q) * q^m ≤ D^(m+1) := by
    rw [pow_succ']
    exact mul_le_mul ((sub_le_self _ hq).trans (hr'.trans hD))
      (pow_le_pow_left₀ hq (hr.trans (hr'.trans hD)) _) (pow_nonneg hq _) hd
  have h₁ := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ η * (3*D)^j * Y by positivity)
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd (show D ≤ 3*D by linarith only [hd]) j)
      (show 0 ≤ η * D^(m+1) by positivity)) hY
  rw [show j+1+m = m+1+j by omega,pow_add D (m+1) j,pow_succ' (3*D)]
  rw [pow_succ' D] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

/-- The first index counts perturbed maps, the second the remaining
ordinary maps. Enlarging only the error constant avoids a loss at
each of the unmodified positions. -/
theorem Segment.bound (h : Segment q r D X Y η n W)
    (hq : 0 ≤ q) (hr : q ≤ r) (hr' : r ≤ 1)
    (hD : 1 ≤ D) (hη : 0 ≤ η) (hY : 0 ≤ Y) (j m : ℕ) (hjm : j+m ≤ n) :
    W j m ≤ q^m * r^j * X + η * D^m * (3*D)^j * Y := by
  induction j generalizing m with
  | zero =>
    simpa only [pow_zero,mul_one] using h.initial m (by simpa only [zero_add] using hjm)
  | succ j ih =>
    have h₁ := ih (m+1) (by omega)
    have h₂ := ih 0 (by omega)
    simp only [pow_zero,one_mul,mul_one] at h₂
    have hp := mul_nonneg (sub_nonneg.mpr hr) (pow_nonneg hq m)
    refine (h.split j m hjm).trans ((add_le_add_left
      (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hp)) _).trans ?_)
    have he := error_step hq hr hr' hD hη hY j m
    rw [pow_succ' q,pow_succ' r]
    linarith only [he]

theorem Segment.output (h : Segment q r D X Y η n W)
    (hq : 0 ≤ q) (hr : q ≤ r) (hr' : r ≤ 1)
    (hD : 1 ≤ D) (hη : 0 ≤ η) (hY : 0 ≤ Y) :
    W n 0 ≤ r^n * X + η * (3*D)^n * Y := by
  simpa only [pow_zero,one_mul,mul_one] using
    h.bound hq hr hr' hD hη hY n 0 (le_refl n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm
end
