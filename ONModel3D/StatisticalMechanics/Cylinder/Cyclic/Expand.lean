module

public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Definition
import Mathlib.Tactic

/-! Multilinearity of an ordered matrix product with an independent summation index in each slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic

open PhaseDiagram.Decay.Deficit Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {I : Type} [Fintype I] [DecidableEq I] {D Q U : Matrix I I ℝ} {P k m : ℕ}

theorem prod_expand (α : Fin m → Type) [∀ i, Fintype (α i)]
    (c : ∀ i, α i → ℝ) (A : ∀ i, α i → Matrix I I ℝ) :
    (List.ofFn fun i => ∑ j, c i j • A i j).prod =
      ∑ j : ∀ i, α i, (∏ i, c i (j i)) • (List.ofFn fun i => A i (j i)).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons,
      ih (fun i => α i.succ) (fun i => c i.succ) (fun i => A i.succ),
      ← (Fin.consEquiv α).sum_comp, Fintype.sum_prod_type, Matrix.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm (c 0 j)]

theorem trace_expand (α : Fin m → Type) [∀ i, Fintype (α i)]
    (c : ∀ i, α i → ℝ) (A : ∀ i, α i → Matrix I I ℝ) :
    (List.ofFn fun i => ∑ j, c i j • A i j).prod.trace =
      ∑ j : ∀ i, α i, (∏ i, c i (j i)) * (List.ofFn fun i => A i (j i)).prod.trace := by
  rw [prod_expand, trace_sum]
  exact sum_congr rfl fun _ _ => trace_smul _ _

theorem difference_trace (D : Matrix I I ℝ) (P : ℕ) (k : Fin m → ℕ)
    (X Y : Fin m → Matrix I I ℝ) :
    (List.ofFn fun i => difference D P (k i) (X i) * Y i * D ^ P).prod.trace =
      ∑ j : (i : Fin m) → Fin (k i + 1), (∏ i, coeff (k i) (j i)) *
        (List.ofFn fun i => D ^ (P + (j i).val) * X i * D ^ (P + (k i - (j i).val)) *
          Y i * D ^ P).prod.trace := by
  simp only [difference, Matrix.sum_mul, Matrix.smul_mul]
  exact trace_expand (fun i => Fin (k i + 1)) (fun i => coeff (k i))
    (fun i j => D ^ (P+j.val) * X i * D ^ (P+(k i-j.val)) * Y i * D ^ P)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic
end
