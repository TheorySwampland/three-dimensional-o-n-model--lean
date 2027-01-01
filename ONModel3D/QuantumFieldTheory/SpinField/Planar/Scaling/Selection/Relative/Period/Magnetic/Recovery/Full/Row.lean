module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Multiply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Pair

/-! Compare two products that differ in one jet-valued input.
Only the varying input has to be treated at full jet order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open Finset
open UniqueCFT.Rigidity.Arc (Jet)
open Local (multiply factor evaluate_multiply)
open scoped Classical

variable {n k : ℕ} {X Y : Type} [Zero X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def testAt (T : Values n (Y →L[ℝ] ℝ)) (y : Y) : Jet ℂ n :=
  evaluate T (ContinuousLinearMap.apply ℝ ℝ y)

omit [Zero X] in
theorem test_product (T : Values n (Y →L[ℝ] ℝ)) (f : (Fin k → X) → Y)
    (U : Fin k → Values n X) :
    pair T (multiply n f U) =
      ∑ σ : Fin k → Index n, testAt T (f (fun i => U i (σ i))) * factor σ := by
  unfold pair
  simp_rw [evaluate_multiply]
  simp only [mul_sum,mul_smul_comm,testAt,evaluate,
    ContinuousLinearMap.apply_apply,sum_mul,smul_mul_assoc]
  rw [sum_comm]

def rest (i : Fin k) (w : {l // l ≠ i} → Index n) :=
  ∏ l ∈ univ.erase i, if h : l = i then 1 else basis n (w ⟨l,h⟩)

def choose (i : Fin k) (U : Fin k → Values n X) (w : {l // l ≠ i} → Index n) (l : Fin k) :=
  if h : l = i then 0 else U l (w ⟨l,h⟩)

theorem row_sum (i : Fin k) (T : Values n (Y →L[ℝ] ℝ)) (f : (Fin k → X) → Y)
    (U : Fin k → Values n X) :
    pair T (multiply n f U) =
      ∑ w : {l // l ≠ i} → Index n, (∑ j,
        testAt T (f (Function.update (choose i U w) i (U i j))) * basis n j) * rest i w := by
  let e := Equiv.funSplitAt i (Index n)
  rw [test_product,← e.symm.sum_comp,Fintype.sum_prod_type_right]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have hp : (fun l => U l (e.symm (j,w) l)) = Function.update (choose i U w) i (U i j) := by
    funext l
    by_cases hl : l = i
    · subst l; simp [e,Equiv.funSplitAt,Equiv.piSplitAt]
    simp [e,Equiv.funSplitAt,Equiv.piSplitAt,hl,choose]
  rw [hp,mul_assoc,factor,← mul_prod_erase _ _ (mem_univ i)]
  have hj : e.symm (j,w) i = j := by simp [e,Equiv.funSplitAt,Equiv.piSplitAt]
  rw [hj]
  refine congrArg (_ * ·) (congrArg (_ * ·) (prod_congr rfl fun l hl => ?_))
  simp [e,Equiv.funSplitAt,Equiv.piSplitAt,(mem_erase.mp hl).1]

theorem single (i : Fin k) (T : Values n (Y →L[ℝ] ℝ)) (f g : (Fin k → X) → Y)
    (U V : Fin k → Values n X) (h : ∀ l, l ≠ i → U l = V l)
    (ht : ∀ x : Fin k → X, (∑ j, testAt T (f (Function.update x i (U i j))) * basis n j) =
      ∑ j, testAt T (g (Function.update x i (V i j))) * basis n j) :
    pair T (multiply n f U) = pair T (multiply n g V) := by
  rw [row_sum i,row_sum i]
  refine sum_congr rfl fun w _ => ?_
  have he : choose i U w = choose i V w := by
    funext l
    by_cases hl : l = i <;> simp [choose,hl,h]
  rw [ht,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
