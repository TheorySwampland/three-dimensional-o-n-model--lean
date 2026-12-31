module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Lens.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform lower bound on the scalar product excludes the nearly external tangency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Filter Metric Set
open Complex (I)
open Corner Corner.Thin
open scoped ComplexConjugate ENNReal Topology
open UniqueCFT.Entropy.PulseWord.Algebra (chargeAt)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Pulse (above)

variable {a b p q z : ℂ} {r s c C h : ℝ}

namespace Lens

private theorem turn_re (p a b : ℂ) :
    2*(turn p a b).re = dist p a ^ 2 + dist p b ^ 2 - dist a b ^ 2 := by
  simp only [turn,Complex.dist_eq,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem major (hpa : dist p a = r) (hpb : dist p b = s)
    (hc : 0 < c) (hr : c ≤ r) (hs : c ≤ s) (hd : dist a b ≤ r+s-c)
    (hi : |(turn p a b).im| ≤ c^2/2) :
    c^2/2 ≤ (turn p a b).re := by
  let u := turn p a b
  have hm := turn_re p a b
  rw [hpa,hpb] at hm
  have he : u.re*u.re + u.im*u.im = (r*s)^2 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm]
    simp only [u,turn,norm_mul,Complex.norm_conj,← dist_eq_norm,hpa,hpb]
  have h₁ : c^2 ≤ r*s+u.re := by
    change c^2 ≤ r*s + (turn p a b).re
    linarith only [hm,pow_le_pow_left₀ dist_nonneg hd 2,
      mul_le_mul_of_nonneg_left hr hc.le,mul_le_mul_of_nonneg_left hs hc.le,sq_nonneg c]
  have h₂ : c^2 ≤ r*s := by rw [sq]; exact mul_le_mul hr hs hc.le (hc.le.trans hr)
  have h₃ : u.im*u.im ≤ (c^2/2)^2 := by rw [← sq,← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi _
  by_contra! hn
  change u.re < c^2/2 at hn
  have ht : c^2/2 < r*s-u.re := by linarith only [hn,h₂]
  have hx := mul_lt_mul_of_pos_left ht (sq_pos_of_pos hc)
  linarith only [hx,he,h₃,mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ r*s-u.re by linarith only [ht,sq_nonneg c]),sq_nonneg (c^2)]

end Lens

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
