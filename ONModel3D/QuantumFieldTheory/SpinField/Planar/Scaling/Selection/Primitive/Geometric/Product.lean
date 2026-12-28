module

public import Mathlib.Analysis.Polynomial.Fourier
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Polynomial.BigOperators

/-! A coefficient estimate for a finite sum of products of univariate
polynomials on a torus. Parseval on one circle is enough. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Geometric

open Polynomial

variable {B : ℝ}

theorem single_bound (p : Polynomial ℂ) (k : ℕ) (hB : 0 ≤ B)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ B) : ‖p.coeff k‖ ≤ B := by
  by_cases hk : k ∈ p.support
  · apply le_of_sq_le_sq _ hB
    refine (Finset.single_le_sum (f := fun j => ‖p.coeff j‖^2)
      (fun _ _ => sq_nonneg _) hk).trans ?_
    rw [p.sum_sq_norm_coeff_eq_circleAverage]
    refine Real.circleAverage_mono_on_of_le_circle
      ((p.continuous.norm.pow 2).continuousOn.circleIntegrable') ?_
    intro z hz
    have hz' : ‖z‖ = 1 := by simpa using hz
    exact pow_le_pow_left₀ (norm_nonneg _) (h z hz') _
  rw [notMem_support_iff.mp hk,norm_zero]
  exact hB

variable {β η : Type} [Fintype β]

theorem product_bound (s : Finset η) (c : η → ℂ) (f : η → β → Polynomial ℂ)
    (k : β → ℕ) (hB : 0 ≤ B) (h : ∀ z : β → ℂ, (∀ i, ‖z i‖ = 1) →
      ‖∑ d ∈ s, c d * ∏ i, (f d i).eval (z i)‖ ≤ B) :
    ‖∑ d ∈ s, c d * ∏ i, (f d i).coeff (k i)‖ ≤ B := by
  classical
  let g (t : Finset β) (z : β → ℂ) (d : η) (i : β) :=
    if i ∈ t then (f d i).coeff (k i) else (f d i).eval (z i)
  have hg (t : Finset β) (z : β → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
      ‖∑ d ∈ s, c d * ∏ i, g t z d i‖ ≤ B := by
    induction t using Finset.induction_on generalizing z with
    | empty => simpa only [g,Finset.notMem_empty,ite_false] using h z hz
    | @insert i t hi ih =>
      let a (d : η) := c d * ∏ j ∈ Finset.univ.erase i, g t z d j
      let p := ∑ d ∈ s, C (a d) * f d i
      have hp (w : ℂ) (hw : ‖w‖ = 1) : ‖p.eval w‖ ≤ B := by
        let y := Function.update z i w
        have hy (j : β) : ‖y j‖ = 1 := by
          by_cases hji : j = i
          · subst j; simpa only [y,Function.update_self] using hw
          simpa only [y,Function.update_of_ne hji] using hz j
        refine le_of_eq_of_le (congrArg norm ?_) (ih y hy)
        unfold p
        rw [eval_finsetSum]
        refine Finset.sum_congr rfl fun d _ => ?_
        unfold a
        rw [eval_mul,eval_C,mul_assoc]
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
        congr 1
        apply congrArg₂ (· * ·)
        · refine Finset.prod_congr rfl fun j hj => ?_
          simp only [g,y,Function.update_of_ne (Finset.mem_erase.mp hj).1]
        simp only [g,ite_eq_right hi,y,Function.update_self]
      refine le_of_eq_of_le (congrArg norm ?_) (single_bound p (k i) hB hp)
      unfold p
      rw [finsetSum_coeff]
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold a
      rw [coeff_C_mul,mul_assoc]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      congr 1
      apply congrArg₂ (· * ·)
      · refine Finset.prod_congr rfl fun j hj => ?_
        simp only [g,Finset.mem_insert,(Finset.mem_erase.mp hj).1,false_or]
      simp only [g,Finset.mem_insert_self,ite_true]
  simpa only [g,Finset.mem_univ,ite_true] using hg Finset.univ (fun _ => 1) (fun _ => norm_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Geometric
