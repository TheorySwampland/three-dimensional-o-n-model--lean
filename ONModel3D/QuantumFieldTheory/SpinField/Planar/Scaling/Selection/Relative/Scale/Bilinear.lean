module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scale.Tensor
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The loss factor of an unnormalized field is retained once in the
product with the inverse coordinate. Factorials in the iterated
Leibniz rule cancel the binomial coefficients. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Strip

open Filter
open scoped Topology

variable {X Y Z U : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : X → Y} {g : X → Z} {o : X} {L C A B : ℝ}

theorem Geometric.increase (h : Geometric f o L C)
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hl : L ≤ A) (hc : C ≤ B) : Geometric f o A B := by
  refine ⟨h.analytic,fun n => (h.bound _).trans ?_⟩
  have hb := hC.trans hc
  gcongr

private theorem cancel (n i : ℕ) (hi : i ≤ n) (L C B : ℝ) :
    (n.choose i : ℝ) * (i.factorial * C * L^i) * ((n-i).factorial * B * L^(n-i)) =
      n.factorial * (C*B) * L^n := by
  have he : (n.choose i : ℝ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  calc
    _ = ((n.choose i : ℝ) * i.factorial * (n-i).factorial) * (C*B) * (L^i * L^(n-i)) := by ring
    _ = _ := by rw [he,← pow_add,Nat.add_sub_of_le hi]

theorem Geometric.product [CompleteSpace Y] [CompleteSpace Z] (hf : Geometric f o L C)
    (hg : Geometric g o L B) (hL : 0 ≤ L) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (T : Y →L[ℝ] Z →L[ℝ] U) (ht : ‖T‖ ≤ 1) :
    Geometric (fun x => T (f x) (g x)) o (2*L) (C*B) := by
  refine ⟨(T.analyticAt_bilinear (f o,g o)).comp₂ hf.analytic hg.analytic,?_⟩
  intro n
  obtain ⟨s,hs,hs',ho⟩ := mem_nhds_iff.mp
    (hf.analytic.eventually_analyticAt.and hg.analytic.eventually_analyticAt)
  have ht₁ : AnalyticOnNhd ℝ f s := fun _ h => (hs h).1
  have ht₂ : AnalyticOnNhd ℝ g s := fun _ h => (hs h).2
  have hv := T.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    (ht₁.contDiffOn hs'.uniqueDiffOn) (ht₂.contDiffOn hs'.uniqueDiffOn) hs'.uniqueDiffOn ho
    (n := n) le_rfl ht
  simp only [iteratedFDerivWithin_of_isOpen _ hs' ho] at hv
  refine hv.trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range (n+1), n.factorial * (C*B) * L^n := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← cancel n i (Finset.mem_range_succ_iff.mp hi)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.bound _) (by positivity))
        (hg.bound _) (norm_nonneg _) (by positivity)
    _ = ((n:ℝ)+1) * (n.factorial * (C*B) * L^n) := by simp [nsmul_eq_mul]
    _ ≤ (2:ℝ)^n * (n.factorial * (C*B) * L^n) := by
      have hn : (n:ℝ)+1 ≤ 2^n := by
        exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
      exact mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by rw [mul_pow]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Strip
