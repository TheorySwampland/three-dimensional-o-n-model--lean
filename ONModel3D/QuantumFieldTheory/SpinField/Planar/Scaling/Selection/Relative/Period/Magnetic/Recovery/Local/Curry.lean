module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Multiply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Apply
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry


/-! Currying the last slot agrees with multiplication on jet
coordinates. This includes products of arbitrary finite arity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local

open UniqueCFT.Rigidity.Arc (Jet)
open Module Finset
open scoped Classical

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k n : ℕ}

theorem evaluate_right (a : Values n (X →L[ℝ] Y)) (v : Values n X) (T : Y →L[ℝ] ℝ) :
    evaluate (Recovery.apply a v) T =
      ∑ j, evaluate a (T.comp (ContinuousLinearMap.apply ℝ Y (v j))) * basis n j := by
  rw [evaluate_apply]
  simp only [pair,evaluate,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply]
  rw [sum_comm]

theorem snoc_factor (σ : Fin k → Index n) (j : Index n) :
    factor (Fin.snoc σ j : Fin (k+1) → Index n) = factor σ * basis n j := by
  rw [factor,Fin.prod_univ_castSucc]
  simp only [Fin.snoc_last,Fin.snoc_castSucc,factor]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem snoc_slot (U : Fin (k+1) → Values n X) (σ : Fin k → Index n) (j : Index n) :
    (fun i => U i ((Fin.snoc σ j : Fin (k+1) → Index n) i)) =
      (Fin.snoc (fun i : Fin k => U i.castSucc (σ i)) (U (Fin.last k) j) :
        Fin (k+1) → X) := by
  funext i
  cases i using Fin.lastCases <;> simp

theorem multiply_right (f : ContinuousMultilinearMap ℝ (fun _ : Fin (k+1) => X) Y)
    (U : Fin (k+1) → Values n X) :
    multiply n f U =
      Recovery.apply (multiply n f.curryRight (fun i : Fin k => U i.castSucc)) (U (Fin.last k)) := by
  refine expand_ext fun T => ?_
  rw [evaluate_multiply,evaluate_right,← Equiv.sum_comp
    (Fin.snocEquiv (fun _ : Fin (k+1) => Index n)),Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [evaluate_multiply,Finset.sum_mul]
  refine sum_congr rfl fun σ _ => ?_
  rw [Fin.snocEquiv_apply,snoc_factor,snoc_slot,smul_mul_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local
end
