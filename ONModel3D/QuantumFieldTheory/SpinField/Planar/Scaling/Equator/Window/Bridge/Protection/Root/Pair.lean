module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root.Atom
import Mathlib.Tactic.FinCases

/-! Summing the two colors of a double root restores one unit
of remaining squared radius at the root. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root

open MeasureTheory NonGaussian Colour
open NonGaussian.Bridge (Graph)
open NonGaussian.Bridge.Chain
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) (n : Config E) {q : I → ℝ}

private theorem outside (x : I) (c : Fin 2) (q : I → ℝ) :
    (∏ i ∈ Finset.univ.erase x,
      M (q i) (base g n c x i + if x = i then 1 else 0) (d g (n c.rev) i)) =
    ∏ i ∈ Finset.univ.erase x, M (q i) (d g (n 0) i) (d g (n 1) i) := by
  refine Finset.prod_congr rfl fun i hi => ?_
  simp only [base,ite_eq_right (Finset.mem_erase.mp hi).1.symm,add_zero]
  fin_cases c
  · rfl
  exact exchange ..

theorem pair (x : I) (hq : 0 ≤ q) :
    leg g n 0 x x q + leg g n 1 x x q = ENNReal.ofReal (q x) * Colour.weight g q n := by
  rw [leg,leg,← ENNReal.ofReal_add (value_nonneg g n 0 _ hq) (value_nonneg g n 1 _ hq),
    Colour.weight,← ENNReal.ofReal_mul (hq x)]
  apply congrArg ENNReal.ofReal
  have he (c : Fin 2) : value g n c (fun i => base g n c x i + if x = i then 1 else 0) q =
      coeff g n * ((∏ i ∈ Finset.univ.erase x, M (q i) (d g (n 0) i) (d g (n 1) i)) *
        M (q x) (d g (n c) x+2) (d g (n c.rev) x)) := by
    rw [value,← Finset.prod_erase_mul _ _ (Finset.mem_univ x),outside]
    simp only [base,ite_true]
  rw [he,he,← mul_add,← mul_add,show (0:Fin 2).rev = 1 by decide,
    show (1:Fin 2).rev = 0 by decide,sum_second]
  rw [← Finset.prod_erase_mul Finset.univ
    (fun i => M (q i) (d g (n 0) i) (d g (n 1) i)) (Finset.mem_univ x)]
  unfold coeff
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root
