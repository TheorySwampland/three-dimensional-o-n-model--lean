module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Graph.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Read
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift.Coefficient
import Mathlib.Tactic.FieldSimp

/-! On the ferromagnetic double graph each tilted word is the true
normalized insertion times the ratio of partition functions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Arm (labels labels_cons labels_nil)
open XY.Current (monomial monomial_zero monomial_mul monomial_single)

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)

theorem physical_coefficient (v : I → ℝ) (hv : 0 ≤ v) (p n : List (Bool × I)) :
    physical g v p n =
      XY.coefficient (double g v hv).charge (double g v hv).coupling
        (labels p / labels n) / vacuum g 1 ^ 2 :=
  physical_signed g v p n

theorem mass_eq (v : I → ℝ) (hv : 0 ≤ v) :
    mass g v = vacuum (double g v hv) 1 / vacuum g 1 ^ 2 := by
  rw [mass, physical_coefficient g v hv, labels_nil, div_one, XY.coefficient_one]
  simp only [vacuum, Graph.weaken_one]

theorem physical_fourier (v : I → ℝ) (hv : 0 ≤ v) (p n : List (Bool × I)) :
    physical g v p n = mass g v *
      XY.fourier (double g v hv).charge (double g v hv).coupling (labels p / labels n) := by
  rw [mass_eq g v hv, physical_coefficient g v hv, XY.fourier]
  simp only [vacuum, Graph.weaken_one]
  have hp := XY.partition_pos (double g v hv).charge (double g v hv).coupling 1
  field_simp

theorem physical_pair (v : I → ℝ) (hv : 0 ≤ v) (i j : Bool × I) :
    physical g v [i] [j] = mass g v * response (double g v hv) 1 i j := by
  rw [physical_fourier g v hv]
  simp only [labels_cons, labels_nil, mul_one, response, Pi.one_apply, Real.sqrt_one,
    one_mul, Graph.weaken_one]

theorem labels_count {J : Type} [Fintype J] [DecidableEq J] (p : List J) :
    monomial XY.evaluation (fun i => p.count i) = labels p := by
  induction p with
  | nil => exact monomial_zero _
  | cons a p ih =>
    have he : (fun i => (a :: p).count i) = Pi.single a 1 + (fun i => p.count i) := by
      funext i
      by_cases hi : i = a
      · subst i
        simp [Nat.add_comm]
      · simp [hi, Ne.symm hi]
    rw [he, monomial_mul, monomial_single, pow_one, ih, labels_cons]

/-- The counts keep the full lists, including repeated and cancelling labels. -/
theorem physical_residual [DecidableEq I] (v : I → ℝ) (hv : 0 ≤ v) (p n : List (Bool × I)) :
    physical g v p n = mass g v *
      Sector.residual (double g v hv) 1 (fun i => p.count i) (fun i => n.count i) := by
  rw [Sector.residual_one, labels_count, labels_count, physical_fourier g v hv]

theorem physical_nonneg {v : I → ℝ} (hv : 0 ≤ v) (p n : List (Bool × I)) :
    0 ≤ physical g v p n := by
  rw [physical_coefficient g v hv]
  exact div_nonneg (XY.coefficient_nonneg _ (double g v hv).nonneg _) (sq_nonneg _)

theorem physical_mono {v w : I → ℝ} (hv : 0 ≤ v) (h : v ≤ w) (p n : List (Bool × I)) :
    physical g v p n ≤ physical g w p n := by
  rw [physical_coefficient g v hv, physical_coefficient g w (hv.trans h)]
  exact div_le_div_of_nonneg_right (StatisticalMechanics.FixedCenter.Large.Lift.coefficient_mono
    _ (double g v hv).nonneg (double_mono g hv h) _) (sq_nonneg _)

theorem mass_mono {v w : I → ℝ} (hv : 0 ≤ v) (h : v ≤ w) : mass g v ≤ mass g w :=
  physical_mono g hv h [] []

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
