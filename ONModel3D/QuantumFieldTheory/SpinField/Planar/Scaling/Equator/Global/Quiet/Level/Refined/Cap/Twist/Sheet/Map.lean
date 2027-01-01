module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Light coordinates in the returning hyperboloid chart. The two
signs use opposite boosts and the same transverse coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sheet

open Real Set Metric
open scoped ComplexConjugate

variable {u w σ L r : ℝ} {z e : ℂ} {p : ℝ × ℂ}

/-- Pull the open unit disk back to the future or past hyperboloid. -/
def inverse (σ u : ℝ) (z : ℂ) : ℝ × ℂ :=
  (σ * (u * (1+‖z‖^2)/(1-‖z‖^2)), (2*u/(1-‖z‖^2)) • z)

def axial (e : ℂ) (p : ℝ × ℂ) := (conj e * p.2).re
def cross (e : ℂ) (p : ℝ × ℂ) := (conj e * p.2).im
def plus (σ : ℝ) (e : ℂ) (p : ℝ × ℂ) := σ*p.1 + axial e p
def minus (σ : ℝ) (e : ℂ) (p : ℝ × ℂ) := σ*p.1 - axial e p

/-- Write the image in a frame whose first spatial axis is e. -/
def boost (σ w : ℝ) (e : ℂ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (σ*((w*plus σ e p + minus σ e p/w)/2),
    ((w*plus σ e p - minus σ e p/w)/2 : ℝ) + (cross e p : ℂ)*Complex.I)

theorem boost_time (σ w : ℝ) (e : ℂ) (p : ℝ × ℂ) :
    (boost σ w e p).1 = σ*((w*plus σ e p + minus σ e p/w)/2) := rfl

theorem boost_real (σ w : ℝ) (e : ℂ) (p : ℝ × ℂ) :
    (boost σ w e p).2.re = (w*plus σ e p - minus σ e p/w)/2 := by simp [boost]

theorem boost_imag (σ w : ℝ) (e : ℂ) (p : ℝ × ℂ) :
    (boost σ w e p).2.im = cross e p := by simp [boost]

theorem plus_eq (hs : |σ| = 1) (he : ‖e‖ = 1) (u : ℝ) (z : ℂ) :
    plus σ e (inverse σ u z) = u*‖z+e‖^2/(1-‖z‖^2) := by
  have hσ := sq_abs σ
  rw [hs,one_pow] at hσ
  have h : ‖z+e‖^2 = ‖z‖^2 + 1 + 2*(conj e*z).re := by
    have hi : ‖e‖^2 = 1 := by rw [he,one_pow]
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.conj_re,Complex.conj_im] at hi ⊢
    linarith only [hi]
  rw [h,plus,axial,inverse,mul_smul_comm,Complex.smul_re,smul_eq_mul,← mul_assoc σ,
    ← sq,← hσ]
  ring

theorem minus_eq (hs : |σ| = 1) (he : ‖e‖ = 1) (u : ℝ) (z : ℂ) :
    minus σ e (inverse σ u z) = u*dist z e^2/(1-‖z‖^2) := by
  have hn : ‖-e‖ = 1 := by rw [norm_neg,he]
  have hh := plus_eq hs hn u z
  rw [plus,axial,map_neg,neg_mul,Complex.neg_re,← sub_eq_add_neg,← sub_eq_add_neg] at hh
  rw [dist_eq_norm]
  exact hh

theorem cross_le (he : ‖e‖ = 1) (z : ℂ) : |(conj e*z).im| ≤ dist z e := by
  have h : (conj e * e).im = 0 := by
    rw [Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
  have hi := Complex.abs_im_le_norm (conj e * (z-e))
  rw [norm_mul,Complex.norm_conj,he,one_mul,mul_sub,Complex.sub_im,h,sub_zero] at hi
  rw [dist_eq_norm]
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sheet
end
