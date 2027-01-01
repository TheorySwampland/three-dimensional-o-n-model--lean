module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Vary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Blend


/-! Collapse a jet product with constant inputs. A single moving input is placed coefficient by coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Level

open Finset Module
open UniqueCFT.Rigidity.Arc (Jet)
open scoped Classical

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k n : ℕ}
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin k => X) Y)


theorem pure_product (c : Fin k → Jet ℂ n) (x : Fin k → X) :
    multiply n f (fun i => Power.pure (c i) (x i)) = Power.pure (∏ i, c i) (f x) := by
  funext l
  have he (σ : Fin k → Index n) := f.map_smul_univ (fun i => component (σ i) (c i)) x
  simp only [multiply,Power.pure,he,smul_smul]
  rw [← Finset.sum_smul,Seed.assemble_product]

theorem constant_product (n : ℕ) (x : Fin k → X) :
    multiply n f (fun i => Power.pure 1 (x i)) = Power.pure 1 (f x) := by
  rw [pure_product,prod_const_one]

theorem one_slot (i : Fin k) (x : Fin k → X) (v : Values n X) :
    multiply n f (Function.update (fun l => Power.pure 1 (x l)) i v) =
      fun j => f (Function.update x i (v j)) := by
  refine expand_ext fun T => ?_
  rw [Full.varying]
  have he (j : Index n) :
      Function.update (fun l => Power.pure (n := n) 1 (x l)) i (Power.pure 1 (v j)) =
        fun l => Power.pure 1 (Function.update x i (v j) l) := by
    funext l
    by_cases h : l = i <;> simp [h]
  simp only [he,constant_product,Power.evaluate_pure,smul_mul_assoc,one_mul]
  rfl

theorem front (f : ContinuousMultilinearMap ℝ (fun _ : Fin (k+1) => X) Y)
    (v : Values n X) (x : Fin k → X) :
    multiply n f (Fin.cons v (fun i => Power.pure 1 (x i))) =
      fun j => f (Fin.cons (v j) x) := by
  let z : Fin (k+1) → X := Fin.cons 0 x
  have he : (Fin.cons v (fun i => Power.pure 1 (x i)) : Fin (k+1) → Values n X) =
      Function.update (fun l => Power.pure 1 (z l)) 0 v := by
    funext i
    cases i using Fin.cases with
    | zero => rw [Function.update_self]; rfl
    | succ i => rw [Function.update_of_ne i.succ_ne_zero]; rfl
  rw [he,one_slot]
  refine funext fun j => congrArg _ (funext fun i => ?_)
  cases i using Fin.cases with
  | zero => rw [Function.update_self]; rfl
  | succ i => rw [Function.update_of_ne i.succ_ne_zero]; rfl

theorem slot_constant (i : Fin k) (x : Fin k → X) (v : Values n X) (y : Index n) :
    multiply n f (Function.update (fun l => Power.pure 1 (x l)) i v) y =
      f.toContinuousLinearMap x i (v y) := by
  rw [one_slot]
  rfl

theorem pure_pair (T : Values n (X →L[ℝ] ℝ)) (x : X) :
    pair T (Power.pure 1 x) = Full.testAt T x := by
  rw [pair_pure]
  simp only [Full.testAt,evaluate,ContinuousLinearMap.apply_apply,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Level
end
