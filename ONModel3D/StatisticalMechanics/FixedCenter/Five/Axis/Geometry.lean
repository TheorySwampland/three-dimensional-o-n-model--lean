module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Split.Definition
import ONModel3D.StatisticalMechanics.PhaseDiagram.Fourier
import Mathlib.Tactic.Linarith

/-! At fixed total squared radius, use a unit spin in four dimensions. The actual
two vectors have scale √d, and each of their scalar products has scale d. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis

open PhaseDiagram
open Moderate.Coupling (Distinct both)
open QuantumFieldTheory.SpinField.Critical
open scoped ComplexConjugate

variable {V : Type}

theorem axes : Distinct (N := 4) 0 1 2 3 := by constructor <;> decide

theorem both_eq_one (τ : Spin 4) : both 0 1 2 3 τ = 1 := by
  have h := Periodic.sum_coordinate_sq τ.val
  rw [norm_eq_of_mem_sphere, one_pow] at h
  change ∑ i : Fin 4, τ.val i ^ 2 = 1 at h
  rw [Fin.sum_univ_four] at h
  rw [both, Moderate.planar, Moderate.planar]
  rw [← add_assoc]
  exact h

/-- The two squared radii and the scalar product at each vertex. -/
def left (d : V → ℝ) (σ : V → Spin 4) (i : V) : ℝ := d i * Moderate.planar 0 1 (σ i)

def right (d : V → ℝ) (σ : V → Spin 4) (i : V) : ℝ := d i * Moderate.planar 2 3 (σ i)

def cross (d : V → ℝ) (σ : V → Spin 4) (i : V) : ℝ :=
  d i * ((σ i).val 0 * (σ i).val 2 + (σ i).val 1 * (σ i).val 3)

/-- The real part of the square of the product with the conjugate. -/
def harmonic (d : V → ℝ) (σ : V → Spin 4) (i : V) : ℝ :=
  2 * cross d σ i ^ 2 - left d σ i * right d σ i

theorem harmonic_eq (d : V → ℝ) (σ : V → Spin 4) (i : V) :
    harmonic d σ i = d i ^ 2 *
      ((Charge.planar 0 1 (σ i).val * conj (Charge.planar 2 3 (σ i).val)) ^ 2).re := by
  simp [harmonic, cross, left, right, Moderate.planar,
    Charge.planar, sq]
  ring

theorem continuous_left (d : V → ℝ) : Continuous (left d) := by
  unfold left Moderate.planar
  fun_prop

theorem continuous_right (d : V → ℝ) : Continuous (right d) := by
  unfold right Moderate.planar
  fun_prop

theorem continuous_cross (d : V → ℝ) : Continuous (cross d) := by
  unfold cross
  fun_prop

theorem continuous_harmonic (d : V → ℝ) : Continuous (harmonic d) := by
  have := continuous_left d
  have := continuous_right d
  have := continuous_cross d
  unfold harmonic
  fun_prop

theorem left_add_right (d : V → ℝ) (σ : V → Spin 4) (i : V) :
    left d σ i + right d σ i = d i := by
  rw [left, right, ← mul_add, ← both, both_eq_one, mul_one]

theorem right_eq_sub (d : V → ℝ) (σ : V → Spin 4) : right d σ = d - left d σ :=
  funext fun i => eq_sub_of_add_eq' (left_add_right d σ i)

theorem left_mem {d : V → ℝ} (hd : 0 ≤ d) (σ : V → Spin 4) : left d σ ∈ Set.Icc 0 d := by
  refine ⟨fun i => mul_nonneg (hd i) (add_nonneg (sq_nonneg _) (sq_nonneg _)), fun i => ?_⟩
  have hr : 0 ≤ right d σ i := mul_nonneg (hd i) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact (le_add_of_nonneg_right hr).trans_eq (left_add_right d σ i)

theorem cross_sq_le {d : V → ℝ} (σ : V → Spin 4) (i : V) :
    cross d σ i ^ 2 ≤ left d σ i * right d σ i := by
  unfold left right cross Moderate.planar
  linarith only [sq_nonneg (d i * ((σ i).val 0 * (σ i).val 3 - (σ i).val 1 * (σ i).val 2))]

theorem abs_cross_le {d : V → ℝ} (hd : d ∈ Set.Icc 0 1) (σ : V → Spin 4) (i : V) :
    |cross d σ i| ≤ 1 := by
  have hx : left d σ i ≤ 1 := (left_mem hd.1 σ).2 i |>.trans (hd.2 i)
  have hy : right d σ i ≤ 1 := by
    rw [right_eq_sub]
    exact (sub_le_self _ ((left_mem hd.1 σ).1 i)).trans (hd.2 i)
  refine (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp ?_
  rw [sq_abs, one_pow]
  exact (cross_sq_le σ i).trans ((mul_le_of_le_one_right ((left_mem hd.1 σ).1 i) hy).trans hx)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis
end
