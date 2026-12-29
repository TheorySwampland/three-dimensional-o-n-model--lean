module

public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Operator
import Mathlib.Tactic.NormNum

/-! An inserted contraction decreases the square sum of the
compressed Gram matrix. The same contraction bounds a quadratic
form on either time face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board

open Matrix StatisticalMechanics.PhaseDiagram.Decay.Deficit
open StatisticalMechanics.Cylinder.Cyclic (top_eq)
open scoped Matrix.Norms.L2Operator

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem gram (V : Matrix I J ℝ) {Z : Matrix I I ℝ} (hZ : ‖Z‖ ≤ 1) :
    (∑ i, ∑ j, (Vᵀ * Z * V) i j ^ 2) ≤ ∑ i, ∑ j, (Vᵀ * V) i j ^ 2 := by
  have htop : Schatten.top Z ≤ 1 := (top_eq Z).trans_le hZ
  have hinner : Schatten.norm 4 (Z*V) ≤ Schatten.norm 4 V :=
    (Schatten.norm_mul_le_top (by norm_num) Z V).trans
      (mul_le_of_le_one_left (Schatten.norm_nonneg _ _) htop)
  have h : Schatten.norm 2 (Vᵀ * Z * V) ≤ Schatten.norm 4 V ^ 2 := by
    rw [Matrix.mul_assoc]
    refine (Schatten.norm_mul_le (p := 4) (q := 4) (by norm_num) (by norm_num)
      (by norm_num) Vᵀ (Z*V)).trans ?_
    rw [Schatten.norm_transpose (by norm_num),pow_two]
    exact mul_le_mul_of_nonneg_left hinner (Schatten.norm_nonneg _ _)
  rw [← Schatten.norm_two_sq,← Schatten.norm_four_pow,show (4:ℕ) = 2*2 by decide,pow_mul]
  exact pow_le_pow_left₀ (Schatten.norm_nonneg _ _) h 2

theorem contract (x : J → ℝ) {Z : Matrix J J ℝ} (hZ : ‖Z‖ ≤ 1) :
    (∑ i, ∑ j, x i * Z i j * x j) ≤ ∑ i, x i ^ 2 := by
  have htop : Schatten.top Z ≤ 1 := (top_eq Z).trans_le hZ
  have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hz : (Z *ᵥ x) ⬝ᵥ (Z *ᵥ x) ≤ x ⬝ᵥ x :=
    (Schatten.mulVec_dot_le Z x).trans
      (mul_le_of_le_one_left hx (pow_le_one₀ (Schatten.top_nonneg Z) htop))
  calc
    _ = x ⬝ᵥ (Z *ᵥ x) := by
      simp only [dotProduct,mulVec,Finset.mul_sum,mul_assoc]
    _ ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt ((Z *ᵥ x) ⬝ᵥ (Z *ᵥ x)) :=
      Schatten.dot_le_sqrt _ _
    _ ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt (x ⬝ᵥ x) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hz) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.mul_self_sqrt hx]; simp only [dotProduct,pow_two]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board
end
