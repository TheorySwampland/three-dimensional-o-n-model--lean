module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Patch.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Exact.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A tangent disk at the final angular scale. Its radius is a
fixed multiple of the angular width, chosen so that the transverse
displacement costs less than a prescribed fraction of the margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Dome

open Set Metric Real
open scoped Pointwise ComplexConjugate
open Exact (scale multiplier reach chart)

variable {p q u r w c R a b s t l : ℝ} {e z : ℂ} {k n N j : ℕ}
    {E F : Set ℂ}

theorem chord (he : ‖e‖ = 1) (a : ℝ) (z : ℂ) :
    dist z (a • e) ^ 2 = (1-a)*‖z‖^2 + a * dist z e ^ 2 - a*(1-a) := by
  rw [← Patch.distance he z (a • e),← Patch.distance he z e,← Patch.norm he z,
    smul_mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,he]
  simp only [one_pow,Complex.ofReal_one,Complex.real_smul,mul_one,dist_eq_norm,
    Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im]
  ring

theorem offset (he : ‖e‖ = 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hz : ‖z‖ ≤ q) :
    dist z (a • e) ^ 2 ≤ (q-a)^2 + dist z e ^ 2 := by
  rw [chord he]
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2)
    (sub_nonneg.mpr ha.2)
  have h₂ := mul_nonneg ha.1 (sq_nonneg (q-1))
  have h₃ := mul_le_of_le_one_left (sq_nonneg (dist z e)) ha.2
  linarith only [h₁,h₂,h₃]

theorem contains (he : ‖e‖ = 1) (ha : q-l*w ∈ Icc (0:ℝ) 1)
    (hp : 0 < l) (hw : 0 < w) (hu : 0 < u) (h₁ : 10000000 ≤ l*c)
    (h₂ : c*w/2 ≤ u) (hz : ‖z‖ ≤ q) (hd : dist z e ≤ 130*w) :
    z ∈ ball ((q-l*w) • e) (l*w + u/256) := by
  have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_pos hp hw).le
  have h₄ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg w)
  have h₅ := offset he ha hz
  rw [mem_ball,← sq_lt_sq₀ dist_nonneg (by positivity)]
  linarith only [h₃,h₄,h₅,pow_le_pow_left₀ dist_nonneg hd 2,sq_nonneg u,sq_pos_of_pos hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Dome
end
