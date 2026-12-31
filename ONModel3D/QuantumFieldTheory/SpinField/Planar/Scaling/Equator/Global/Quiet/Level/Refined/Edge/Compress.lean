module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Network
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Inversion converts a sloping strip, including both unbounded tails, to a fixed pair of disjoint slits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Filter Metric Set
open Complex (I)
open UniqueCFT.Geometry.Pulse (above)
open scoped ComplexConjugate Topology ENNReal
open Corner Corner.Thin
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarRigid)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (conjugate conjugate_mul)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {P Q Z : Set ℂ} {C c h : ℝ}

def middle (u : ℝ) := {z : ℂ | 1/8 ≤ z.re ∧ z.re ≤ 9/8 ∧ |z.im| ≤ u*|z.re|}

def tails (u : ℝ) := {z : ℂ | (z.re ≤ -(1/8) ∨ 11/8 ≤ z.re) ∧ |z.im| ≤ u*|z.re|}

variable {z : ℂ} {u : ℝ}

private theorem estimate (hu : 0 < u) (hz : 1/8 ≤ |z.re|) (hi : |z.im| ≤ u*|z.re|) :
    |(Corner.flip z).re| ≤ 8 ∧ |(Corner.flip z).im| < 9*u := by
  have hp : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) (hz.trans (Complex.abs_re_le_norm _))
  have hs : 0 < ‖z‖ ^ 2 := by positivity
  rw [flip_eq,Complex.smul_re,Complex.smul_im,smul_eq_mul,smul_eq_mul,
    abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hs),inv_mul_le_iff₀ hs,inv_mul_lt_iff₀ hs]
  have he : |z.re| ≤ ‖z‖^2*8 := by
    have hl := hz.trans (Complex.abs_re_le_norm _)
    linarith only [Complex.abs_re_le_norm z,mul_le_mul_of_nonneg_left hl hp.le]
  exact ⟨he,hi.trans_lt ((mul_le_mul_of_nonneg_left he hu.le).trans_lt (by
    linarith only [mul_pos hu hs]))⟩

private theorem away (hz : z.re ≤ -(1/8) ∨ 11/8 ≤ z.re) : 1/8 ≤ |z.re| := by
  rcases hz with hl|hr
  · linarith only [hl,neg_le_abs z.re]
  · linarith only [hr,le_abs_self z.re]

private theorem low (hz : z.re ≤ -(1/8) ∨ 11/8 ≤ z.re) :
    (Corner.flip z).re < 3/4 := by
  have hp : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) ((away hz).trans (Complex.abs_re_le_norm _))
  rw [flip_eq,Complex.smul_re,smul_eq_mul,inv_mul_lt_iff₀ (by positivity)]
  rcases hz with h|h
  · linarith only [h,sq_nonneg ‖z‖]
  have hs := mul_le_mul_of_nonneg_right h (show 0 ≤ z.re by linarith only [h])
  linarith only [h,hs,pow_le_pow_left₀ (by linarith only [h] : 0 ≤ z.re)
    ((le_abs_self z.re).trans (Complex.abs_re_le_norm _)) 2]

private theorem high (hu : u ≤ 1/8) (hz : z ∈ middle u) : 4/5 < (Corner.flip z).re := by
  obtain ⟨hl,hr,hi⟩ := hz
  have hp : 0 < z.re := by linarith only [hl]
  rw [abs_of_pos hp] at hi
  have hn := hp.trans_le ((le_abs_self z.re).trans (Complex.abs_re_le_norm _))
  rw [flip_eq,Complex.smul_re,smul_eq_mul,lt_inv_mul_iff₀ (by positivity),Complex.sq_norm,
    Complex.normSq_apply]
  have hd := pow_le_pow_left₀ (abs_nonneg _) (hi.trans (mul_le_mul_of_nonneg_right hu hp.le)) 2
  rw [sq_abs] at hd
  linarith only [hp,hd,mul_le_mul_of_nonneg_right hr hp.le]

theorem middle_slit (hp : 0 < u) (hu : u ≤ 1/8) :
    Corner.flip ⁻¹' middle u ⊆ slit (9/2) (37/10) (9*u) := by
  rw [← (show Function.Involutive Corner.flip from flip_twice).image_eq_preimage_symm]
  rintro _ ⟨z,hz,rfl⟩
  have he := estimate hp (hz.1.trans (le_abs_self _)) hz.2.2
  exact ⟨abs_lt.mpr ⟨by linarith only [high hu hz],by linarith only [(abs_le.mp he.1).2]⟩,he.2⟩

theorem tails_slit (hp : 0 < u) :
    Corner.flip ⁻¹' tails u ⊆ slit (-4) (19/4) (9*u) := by
  rw [← (show Function.Involutive Corner.flip from flip_twice).image_eq_preimage_symm]
  rintro _ ⟨z,hz,rfl⟩
  have he := estimate hp (away hz.1) hz.2
  exact ⟨abs_lt.mpr ⟨by linarith only [(abs_le.mp he.1).1],by linarith only [low hz.1]⟩,he.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
