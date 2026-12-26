module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Push.Distance

/-! Returning to the original frame changes either complex projection by at most the sum of the two displacements in the lifted frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Push

open Finset MeasureTheory Real
open Four.Stream (Graph)
open Moderate.Coupling (Distinct)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open PhaseDiagram
open LeeYang (prior)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {a b c d : Fin N} {δ C : ℝ}

theorem norm_cos_mul (θ : ℝ) (z : ℂ) : ‖(cos θ : ℂ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one θ)

theorem norm_sin_mul (θ : ℝ) (z : ℂ) : ‖(sin θ : ℂ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one θ)

variable (hd : Distinct a b c d)

theorem rotate_first_sub (θ : ℝ) (p q : Spin N) :
    ‖coord a b (rotate hd θ p) - coord a b (rotate hd θ q)‖ ≤
      ‖coord a b p - coord a b q‖ + ‖coord c d p - coord c d q‖ := by
  rw [rotate_first, rotate_first, sub_sub_sub_comm, ← mul_sub, ← mul_sub]
  exact (norm_sub_le _ _).trans (add_le_add (norm_cos_mul _ _) (norm_sin_mul _ _))

theorem rotate_second_sub (θ : ℝ) (p q : Spin N) :
    ‖coord c d (rotate hd θ p) - coord c d (rotate hd θ q)‖ ≤
      ‖coord a b p - coord a b q‖ + ‖coord c d p - coord c d q‖ := by
  rw [rotate_second, rotate_second, add_sub_add_comm, ← mul_sub, ← mul_sub]
  exact (norm_add_le _ _).trans (add_le_add (norm_sin_mul _ _) (norm_cos_mul _ _))

variable (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
include hδ hδ'

variable (hC : 1 ≤ C) (hsmall : δ*C^2 ≤ 1)
include hC hsmall

theorem undo_first_sub (θ : ℝ) (neg : Bool) (q : Spin N)
    (hr : ‖coord a b (rotate hd θ q)‖ ≤ 1/C) :
    ‖coord a b (undo hd θ δ neg q) - coord a b q‖ ≤ 8/C := by
  have h := rotate_first_sub hd (-θ) (bump hd δ neg (rotate hd θ q)) (rotate hd θ q)
  rw [rotate_neg] at h
  refine h.trans ((add_le_add (first_sub hd hδ hδ' hC hsmall neg _ hr)
    (second_sub hd hδ hδ' hC hsmall neg _)).trans_eq ?_)
  ring

theorem undo_second_sub (θ : ℝ) (neg : Bool) (q : Spin N)
    (hr : ‖coord a b (rotate hd θ q)‖ ≤ 1/C) :
    ‖coord c d (undo hd θ δ neg q) - coord c d q‖ ≤ 8/C := by
  have h := rotate_second_sub hd (-θ) (bump hd δ neg (rotate hd θ q)) (rotate hd θ q)
  rw [rotate_neg] at h
  refine h.trans ((add_le_add (first_sub hd hδ hδ' hC hsmall neg _ hr)
    (second_sub hd hδ hδ' hC hsmall neg _)).trans_eq ?_)
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Push
end
