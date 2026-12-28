module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Conjugate.Isometry
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module

/-! The pullback of a dilation under an axial ball automorphism is a
linear combination of a dilation and the sum of the translation and
special conformal vector fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Stress.Geometry Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace Insertion.Radial
namespace Conjugate

open WardFlux.Chart (den move)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {u : Point 2} {j : Fin 3}
    {m n : ℕ} {x : Config 2 n} {y : Config 2 m}

def velocity (j : Fin 3) (t : ℝ) (u : Point 2) : Point 2 :=
  (1 + t ^ 2) • u - t • (axis j + WardFlux.specialField u j)

def alpha (j : Fin 3) (t : ℝ) (u : Point 2) : ℝ :=
  1 + t ^ 2 - 2 * t * u j

theorem velocity_eq (j : Fin 3) (t : ℝ) (u : Point 2) :
    velocity j t u = alpha j t u • u - (t * (1 - radius u ^ 2)) • axis j := by
  rw [velocity, WardFlux.specialField, alpha]
  module

def path (j : Fin 3) (t : ℝ) (u : Point 2) (s : ℝ) : Point 2 := u + s • velocity j t u

@[simp] theorem path_zero (j : Fin 3) (t : ℝ) (u : Point 2) : path j t u 0 = u := by simp [path]

theorem path_deriv (j : Fin 3) (t : ℝ) (u : Point 2) :
    HasDerivAt (path j t u) (velocity j t u) 0 :=
  ray_deriv _ _

private theorem square_motion (v w : Point 2) :
    HasDerivAt (fun s : ℝ => radius (v + s • w) ^ 2) (2 * (v ⬝ᵥ w)) 0 := by
  have he : (fun s : ℝ => radius (v + s • w) ^ 2) =
      fun s : ℝ => radius v ^ 2 + s * (2 * (v ⬝ᵥ w)) + s ^ 2 * radius w ^ 2 := by
    funext s
    simp only [radius_sq, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm w v]
    ring
  rw [he]
  have h := hasDerivAt_id' (0 : ℝ)
  exact (((h.mul_const (2 * (v ⬝ᵥ w))).const_add _).add
    ((h.pow 2).mul_const (radius w ^ 2))).congr_deriv (by norm_num)

theorem path_square (j : Fin 3) (t : ℝ) (u : Point 2) :
    HasDerivAt (fun s => radius (path j t u s) ^ 2)
      (alpha j t u * radius u ^ 2 + den j t u - (1 - radius u ^ 2)) 0 := by
  refine (square_motion u (velocity j t u)).congr_deriv ?_
  rw [velocity_eq, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← radius_sq, show u ⬝ᵥ axis j = u j by simp [axis], alpha, den]
  ring

theorem path_den (j : Fin 3) (t : ℝ) (u : Point 2) :
    HasDerivAt (fun s => den j t (path j t u s)) (2 * t * (t - u j) * den j t u) 0 := by
  have hp := hasDerivAt_pi.mp (path_deriv j t u) j
  refine (((hp.const_mul (2 * t)).const_sub 1).add
    ((path_square j t u).const_mul (t ^ 2))).congr_deriv ?_
  have he : axis (d := 2) j j = 1 := by simp [axis]
  rw [velocity_eq, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, he, smul_eq_mul, smul_eq_mul,
    alpha, den]
  ring

theorem path_move (hd : 0 < den j t u) :
    HasDerivAt (fun s => move j t (path j t u s)) (shift j t u) 0 := by
  have hn := (path_deriv j t u).sub (((path_square j t u).const_mul t).smul_const
    (axis (d := 2) j))
  have hp := (path_den j t u).inv (by simpa only [path_zero] using hd.ne')
  refine (hp.smul hn).congr_deriv ?_
  simp only [Pi.inv_apply, Pi.sub_apply, path_zero, velocity_eq, shift, WardFlux.Chart.move]
  funext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  unfold alpha stretch
  ring

theorem path_shift (hd : 0 < den j t u) :
    HasDerivAt (fun s => shift j t (path j t u s)) (stretch t • shift j t u) 0 :=
  ((path_move hd).const_smul (stretch t)).sub_const (t • axis j)

theorem path_weight (ht : 0 < stretch t) (hd : 0 < den j t u) (Δ : ℝ) :
    HasDerivAt (fun s => weight Δ j t (path j t u s))
      ((2 * Δ * t * (u j - t)) * weight Δ j t u) 0 := by
  have h₁ := (path_den j t u).inv (by simpa only [path_zero] using hd.ne')
  have h₂ := h₁.const_mul (stretch t)
  have h₃ : HasDerivAt (fun s => stretch t / den j t (path j t u s))
      (stretch t * (-(2 * t * (t - u j) * den j t u) / den j t u ^ 2)) 0 := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, path_zero] using h₂
  have hp := (div_pos ht hd).ne'
  refine (h₃.rpow_const (p := Δ) (Or.inl (by simpa only [path_zero] using hp))).congr_deriv ?_
  rw [path_zero, Real.rpow_sub_one hp, weight]
  field_simp
  ring

end Conjugate
end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
