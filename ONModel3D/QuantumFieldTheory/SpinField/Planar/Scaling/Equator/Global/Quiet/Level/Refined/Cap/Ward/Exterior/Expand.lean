module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exterior.Definition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Expand a translated special conformal vector field into its
quadratic, angular, dilation and translation terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Exterior

open QFTInfra.Foundation (Point Config radius)
open QFTInfra.CFT (axis inversion ScalarStressKernel)
open Stress.Insertion.Radial
open Stress.Geometry (radius_pos)
open Filter
open scoped Topology RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d : ℝ} {n : ℕ}
    {w x : Config 2 n} {v : Space G Δ}

def diagonal (n : ℕ) (a : Point 2) : Config 2 n := fun _ => a

theorem shifted_special (x : Config 2 n) (a : Point 2) (i : Fin 3) :
    special (x + diagonal n a) i =
      special x i + (2*a i) • x -
      (2*a 0) • Stress.Insertion.Radial.angular x i 0 -
      (2*a 1) • Stress.Insertion.Radial.angular x i 1 -
      (2*a 2) • Stress.Insertion.Radial.angular x i 2 +
      (2*a i*a 0) • translation n 0 + (2*a i*a 1) • translation n 1 +
      (2*a i*a 2) • translation n 2 - radius a ^ 2 • translation n i := by
  funext k b
  have hs (p : Point 2) : radius p ^ 2 = p 0 * p 0 + p 1 * p 1 + p 2 * p 2 := by
    rw [Stress.Geometry.radius_sq]
    exact Fin.sum_univ_three (fun i : Fin 3 => p i * p i)
  simp only [special,Stress.Insertion.Radial.angular,diagonal,translation,
    hs,Pi.add_apply,Pi.smul_apply,
    Pi.sub_apply,smul_eq_mul]
  fin_cases b <;> simp [axis,Pi.single_apply] <;> split_ifs <;> ring

theorem shifted_coefficient (Δ : ℝ) (x : Config 2 n) (a : Point 2) (i : Fin 3) :
    specialCoefficient Δ (x + diagonal n a) i =
      specialCoefficient Δ x i + 2*a i*((n:ℝ)*Δ) := by
  simp only [specialCoefficient,Pi.add_apply,diagonal,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

def translationDerivative (F : Config 2 n → ℝ) (x : Config 2 n) (i : Fin 3) :=
  -fderiv ℝ F x (translation n i)

def twistDerivative (F : Config 2 n → ℝ) (x : Config 2 n) (i j : Fin 3) :=
  fderiv ℝ F x (Stress.Insertion.Radial.angular x i j)

def action (Δ : ℝ) (F : Config 2 n → ℝ) (x : Config 2 n) (a : Point 2) (i : Fin 3) :=
  -fderiv ℝ F x (special (x + diagonal n a) i) -
    specialCoefficient Δ (x + diagonal n a) i * F x

theorem twist_same (F : Config 2 n → ℝ) (x : Config 2 n) (i : Fin 3) :
    twistDerivative F x i i = 0 := by
  have he : Stress.Insertion.Radial.angular x i i = 0 := by
    funext k
    exact sub_self _
  rw [twistDerivative,he,map_zero]

theorem twist_swap (F : Config 2 n → ℝ) (x : Config 2 n) (i j : Fin 3) :
    twistDerivative F x j i = -twistDerivative F x i j := by
  have he : Stress.Insertion.Radial.angular x j i = -Stress.Insertion.Radial.angular x i j := by
    funext k
    exact (neg_sub _ _).symm
  rw [twistDerivative,twistDerivative,he,map_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Exterior
end
