module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Corner.Tube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Rescale the spectral tube to the physical grid while preserving the two orders of time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Corner

open MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Rotation
open NonGaussian (betaChi)
open Light.Plane (Whole forward)
open Recovery.Plane.Cone (spatial spatial_forward)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {p η a b d : ℝ} {N k : ℕ}

/-- The coordinates of the two planar displacements and the signed time shift. -/
def node (a b : ℝ) (N i j : ℕ) (l : ℤ) : Triple :=
  ((a:ℂ)+(i:ℂ)/N,(b:ℂ)+(j:ℂ)/N,(l:ℂ)/N)

def tangent (j : ℕ) (l : ℤ) : Site :=
  Pi.single 1 (-2*l) + Pi.single 2 (2*(j:ℤ))

@[simp] theorem tangent_zero (j : ℕ) (l : ℤ) : tangent j l 0 = 0 := by simp [tangent]

private def position (k i j : ℕ) (l : ℤ) : Site :=
  Pi.single 0 ((k+2*i:ℕ):ℤ) + tangent j l

private theorem across_position (k i j : ℕ) (l : ℤ) :
    Spectrum.across 0 (position k i j l) = tangent j l := by
  funext t
  by_cases he : t = 0
  · simp [he]
  simp [position,Spectrum.across,he]

private def rescale (a b : ℝ) (k N : ℕ) (u : Triple) : Triple :=
  ((k:ℂ)+(2*(N:ℂ))*(u.1-a), (2*(N:ℂ))*(u.2.1-b), -(2*(N:ℂ))*u.2.2)

private theorem rescale_node (a b : ℝ) (hN : 0 < N) (k i j : ℕ) (l : ℤ) :
    rescale a b k N (node a b N i j l) =
      ((position k i j l 0:ℂ),(position k i j l 2:ℂ),(position k i j l 1:ℂ)) := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [rescale,node,position,tangent]
  repeat' constructor
  all_goals field_simp

private theorem rescale_room (hk : 2*a*(N:ℝ) ≤ k) (b : ℝ)
    {z w s : ℂ} (h : Room p z w s) :
    let u := rescale a b k N (z,w,s)
    Room p u.1 u.2.1 u.2.2 := by
  dsimp only [rescale,Room]
  simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,
    Complex.neg_re,Complex.neg_im,Complex.re_ofNat,Complex.im_ofNat,mul_zero,zero_mul,
    add_zero,sub_zero,neg_zero]
  have hn : 0 ≤ 2*(N:ℝ) := by positivity
  rw [mul_pow (2*(N:ℝ)) _,mul_pow (-(2*(N:ℝ))) _,neg_sq,← mul_add,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hn]
  unfold Room at h
  linarith only [hk,mul_le_mul_of_nonneg_left h hn]

theorem extend (h : Full hν p η) (hη : 0 < η) (hN : 0 < N)
    (hk : 2*a*(N:ℝ) ≤ k) (b : ℝ) {x y : Whole ν} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∃ F : Triple → ℂ, Tube p F ∧
      ∀ (i j : ℕ) (l : ℤ), ‖F (node a b N i j l) - inner ℂ x
        (spatial hν (tangent j l) (by simp) ((forward hν ^ (k+2*i)) y))‖ ≤
          Real.exp (-(2*a*η)*(N:ℝ)) := by
  obtain ⟨f,hf,he⟩ := h x y hx hy
  refine ⟨f ∘ rescale a b k N,⟨hf.entire.comp (by unfold rescale; fun_prop),?_⟩,?_⟩
  · exact fun _ _ _ hu => hf.bound _ _ _ (rescale_room hk b hu)
  intro i j l
  have hv : position k i j l 0 = ((k+2*i:ℕ):ℤ) := by simp [position]
  have hm := he (position k i j l) (by rw [hv]; omega)
  rw [Function.comp_apply,rescale_node a b hN]
  simp only [across_position,hv,Int.toNat_natCast,Int.cast_natCast] at hm
  rw [hv,Int.cast_natCast]
  apply hm.trans
  rw [Real.exp_le_exp,Nat.cast_add]
  have ht : 0 ≤ ((2*i:ℕ):ℝ) := Nat.cast_nonneg _
  linarith only [mul_le_mul_of_nonneg_right (hk.trans (le_add_of_nonneg_right ht)) hη.le]

end Corner

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
