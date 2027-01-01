module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Operator
import Mathlib.Tactic.Linarith

/-! A product with pure satellite inputs reads the moving central column against the fixed exterior, times the product of the satellite weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Filter Finset
open scoped Topology Classical

open UniqueCFT.Rigidity.Arc (Jet)
open Power (shift)
open Recovery.Local (multiply)
variable {n k : ℕ} {X Y I : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open Power (evaluate_pure)
open Full (testAt)

theorem pure_slots (f : ContinuousMultilinearMap ℝ (fun _ : Fin k => X) Y)
    (t : Fin k → Jet ℂ n) (x : Fin k → X) :
    multiply n f (fun i => Power.pure (t i) (x i)) = Power.pure (∏ i, t i) (f x) := by
  funext l
  have he (σ : Fin k → Index n) := f.map_smul_univ
    (fun i => component (σ i) (t i)) x
  simp only [multiply,Power.pure,he,smul_smul]
  rw [← Finset.sum_smul,assemble_product]

theorem vector_basis (v : Values n X) :
    vector (basis n) (fun j => Power.pure 1 (v j)) = v := by
  refine expand_ext fun f => ?_
  rw [evaluate_vector]
  simp only [evaluate_pure,mul_smul_comm,mul_one]
  rfl

theorem pure_tail (f : ContinuousMultilinearMap ℝ (fun _ : Fin (k+1) => X) Y)
    (t : Jet ℂ n) (x : Fin k → X) (v : Values n X) (T : Values n (Y →L[ℝ] ℝ)) :
    pair T (multiply n f (Fin.cons v (fun i => Power.pure t (x i)))) =
      t^k * ∑ j, testAt T (f (Fin.cons (v j) x)) * basis n j := by
  have he (j) : Fin.cons (Power.pure 1 (v j)) (fun i => Power.pure t (x i)) =
      fun i => Power.pure ((Fin.cons 1 (fun _ : Fin k => t) : Fin (k+1) → Jet ℂ n) i) ((Fin.cons (v j) x : Fin (k+1) → X) i) := by
    funext i
    cases i using Fin.cases <;> rfl
  conv_lhs => rw [← vector_basis v]
  rw [head_vector,pair_vector,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [he,pure_slots,pair_pure,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,prod_const,card_univ,Fintype.card_fin,one_mul,testAt]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
