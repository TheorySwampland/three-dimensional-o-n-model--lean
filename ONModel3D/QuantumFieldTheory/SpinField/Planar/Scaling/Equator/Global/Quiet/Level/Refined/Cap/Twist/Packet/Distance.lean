module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Packet.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Distances to the two fixed exterior centers control ordinary
distance on the disk of radius two. A pair of short circular
layers therefore determines a small transverse test region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Packet

open Set Metric
open Refined.Piece (charge Edge edge)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {s w t a r R : ℝ} {p c z y : ℂ} {N S T : Set ℂ}
    {K L : Finset (ℂ × ℝ)} {i j : ℂ × ℝ} {m n : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}

def east : ℂ := 10

def north : ℂ := 10*Complex.I

theorem east_norm : ‖east‖ = 10 := by norm_num [east]

theorem north_norm : ‖north‖ = 10 := by norm_num [north,norm_mul]

private theorem east_square (z : ℂ) :
    (dist z east)^2 = ‖z‖^2 - 20*z.re + 100 := by
  simp only [dist_eq_norm,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,east,
    Complex.sub_re,Complex.sub_im,Complex.re_ofNat,Complex.im_ofNat]
  ring

private theorem north_square (z : ℂ) :
    (dist z north)^2 = ‖z‖^2 - 20*z.im + 100 := by
  simp only [dist_eq_norm,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,north,
    Complex.sub_re,Complex.sub_im,Complex.mul_I_re,Complex.mul_I_im,Complex.re_ofNat,
    Complex.im_ofNat]
  ring

private theorem square {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ d)
    (hh : |a-b| ≤ s) : |a^2-b^2| ≤ d*s := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg ha hb)]
  exact mul_le_mul hs hh (abs_nonneg _) ((add_nonneg ha hb).trans hs)

theorem near (hz : ‖z‖ ≤ 2) (hy : ‖y‖ ≤ 2)
    (ha : |dist z east-dist y east| ≤ s) (hb : |dist z north-dist y north| ≤ s) :
    dist z y ≤ 4*s := by
  have hs (c : ℂ) (he : ‖c‖ = 10) (h : |dist z c-dist y c| ≤ s) :
      |dist z c ^2 - dist y c ^2| ≤ 24*s := by
    refine square dist_nonneg dist_nonneg ?_ h
    have he₁ := dist_triangle z 0 c
    have he₂ := dist_triangle y 0 c
    rw [dist_zero_right,dist_zero_left] at he₁ he₂
    linarith only [he₁,he₂,hz,hy,he]
  have hv := abs_le.mp (square (norm_nonneg z) (norm_nonneg y)
    (show ‖z‖+‖y‖ ≤ 4 by linarith only [hz,hy]) (abs_norm_sub_norm_le z y))
  rw [← dist_eq_norm] at hv
  have h₁ := hs east east_norm ha
  have h₂ := hs north north_norm hb
  rw [east_square,east_square,abs_le] at h₁
  rw [north_square,north_square,abs_le] at h₂
  have hr : |z.re-y.re| ≤ (dist z y + 6*s)/5 := abs_le.mpr
    ⟨by linarith only [h₁.2,hv.1],by linarith only [h₁.1,hv.2]⟩
  have hi : |z.im-y.im| ≤ (dist z y + 6*s)/5 := abs_le.mpr
    ⟨by linarith only [h₂.2,hv.1],by linarith only [h₂.1,hv.2]⟩
  have hd := Complex.norm_le_abs_re_add_abs_im (z-y)
  rw [← dist_eq_norm,Complex.sub_re,Complex.sub_im] at hd
  linarith only [hr,hi,hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Packet
end
