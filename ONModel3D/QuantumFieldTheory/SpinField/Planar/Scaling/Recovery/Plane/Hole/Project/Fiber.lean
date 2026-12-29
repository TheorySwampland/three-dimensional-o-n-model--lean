module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Ring

/-! A real unit vector on each fiber gives the orthogonal projection
onto that vector on the corresponding block of the Euclidean space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Project

open Matrix Finset

variable {A X : Type} [DecidableEq X]

def fiberMatrix (key : A → X) (u : A → ℝ) : Matrix A A ℂ :=
  fun p q => if key p = key q then ((u p * u q : ℝ) : ℂ) else 0

def FiberNormalized [Fintype A] (key : A → X) (u : A → ℝ) : Prop :=
  ∀ x, (∑ p : A, if key p = x then u p ^ 2 else 0) = 1

theorem fiberMatrix_star (key : A → X) (u : A → ℝ) :
    star (fiberMatrix key u) = fiberMatrix key u := by
  ext p q
  change star (fiberMatrix key u q p) = fiberMatrix key u p q
  by_cases h : key p = key q
  · simp only [fiberMatrix]
    rw [ite_eq_left h.symm, ite_eq_left h, mul_comm (u q) (u p)]
    simp
  · simp [fiberMatrix, h, Ne.symm h]

theorem fiberMatrix_mul_self [Fintype A] {key : A → X} {u : A → ℝ}
    (hu : FiberNormalized key u) : fiberMatrix key u * fiberMatrix key u = fiberMatrix key u := by
  ext p q
  rw [Matrix.mul_apply]
  by_cases hpq : key p = key q
  · have hweight : (∑ r : A, ((if key r = key p then u r ^ 2 else 0 : ℝ) : ℂ)) = 1 := by
      exact_mod_cast hu (key p)
    calc
      _ = ∑ r : A, ((u p * u q : ℝ) : ℂ) *
          ((if key r = key p then u r ^ 2 else 0 : ℝ) : ℂ) := by
        apply sum_congr rfl
        intro r _
        by_cases hr : key r = key p
        · simp only [fiberMatrix, hr, hpq, ite_true]
          push_cast
          ring
        · have hpr : key p ≠ key r := Ne.symm hr
          simp [fiberMatrix, hpr, hr]
      _ = _ := by rw [← mul_sum, hweight, mul_one]; simp [fiberMatrix, hpq]
  · rw [show fiberMatrix key u p q = 0 from ite_eq_right hpq]
    refine sum_eq_zero fun r _ => ?_
    by_cases hr : key r = key p
    · have hrq : key r ≠ key q := fun h => hpq (hr.symm.trans h)
      simp [fiberMatrix, hrq]
    · simp [fiberMatrix, Ne.symm hr]

variable [Fintype A] [DecidableEq A]

theorem fiberOperator_star (key : A → X) (u : A → ℝ) :
    star (toEuclideanCLM (𝕜 := ℂ) (n := A) (fiberMatrix key u)) = toEuclideanCLM (𝕜 := ℂ) (n := A) (fiberMatrix key u) := by
  rw [← map_star, fiberMatrix_star]

theorem fiberOperator_mul_self {key : A → X} {u : A → ℝ} (hu : FiberNormalized key u) :
    toEuclideanCLM (𝕜 := ℂ) (n := A) (fiberMatrix key u) * toEuclideanCLM (𝕜 := ℂ) (n := A) (fiberMatrix key u) =
      toEuclideanCLM (𝕜 := ℂ) (n := A) (fiberMatrix key u) := by
  rw [← map_mul, fiberMatrix_mul_self hu]

theorem fiberOperator_norm_le_one {key : A → X} {u : A → ℝ} (hu : FiberNormalized key u) :
    ‖toEuclideanCLM (𝕜 := ℂ) (n := A) (fiberMatrix key u)‖ ≤ 1 :=
  IsStarProjection.norm_le _ ⟨fiberOperator_mul_self hu, fiberOperator_star key u⟩

section Product

variable {Y : Type} (w : X → Y → ℝ)

def M : Matrix (X × Y) (X × Y) ℂ :=
  fiberMatrix Prod.fst fun p => w p.1 p.2

theorem M_apply (p q : X × Y) :
    M w p q = if p.1 = q.1 then ((w p.1 p.2 * w p.1 q.2 : ℝ) : ℂ) else 0 := by
  by_cases h : p.1 = q.1 <;> simp [M, fiberMatrix, h]

theorem M_star : star (M w) = M w :=
  fiberMatrix_star _ _

variable [Fintype X] [Fintype Y]

theorem M_fiberNormalized (hw : ∀ x, ∑ y, w x y ^ 2 = 1) :
    FiberNormalized Prod.fst (fun p : X × Y => w p.1 p.2) := by
  intro x
  rw [Fintype.sum_prod_type_right, ← hw x]
  classical
  exact sum_congr rfl fun y _ => by simp

theorem M_mul_self (hw : ∀ x, ∑ y, w x y ^ 2 = 1) : M w * M w = M w :=
  fiberMatrix_mul_self (M_fiberNormalized w hw)

theorem M_norm_le_one [DecidableEq Y] (hw : ∀ x, ∑ y, w x y ^ 2 = 1) :
    ‖toEuclideanCLM (𝕜 := ℂ) (n := X × Y) (M w)‖ ≤ 1 :=
  fiberOperator_norm_le_one (M_fiberNormalized w hw)

end Product
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Project
end
