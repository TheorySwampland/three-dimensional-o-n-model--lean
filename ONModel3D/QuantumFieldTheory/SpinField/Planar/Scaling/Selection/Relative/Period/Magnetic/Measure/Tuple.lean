module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Map
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-! The product of a finite tuple of local functionals is a
continuous multilinear map of norm at most one, including the
empty tuple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.N

open Filter MeasureTheory Network
open scoped Topology

variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {n : ℕ}

open Function

def prepend (p : Ω × (Fin n → Ω)) : Fin (n+1) → Ω := Fin.cons p.1 p.2

theorem measurable_prepend : Measurable (prepend (Ω := Ω) (n := n)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  cases i using Fin.cases with
  | zero => simpa only [prepend,Fin.cons_zero] using
      (measurable_fst : Measurable (Prod.fst : Ω × (Fin n → Ω) → Ω))
  | succ i =>
    simp only [prepend,Fin.cons_succ]
    exact (measurable_pi_apply _).comp measurable_snd

def tuple : ∀ {n : ℕ}, (Fin n → N Ω) → N (Fin n → Ω)
  | 0, _ => dirac Fin.elim0
  | _+1, x => reindex prepend measurable_prepend (product (x 0) (tuple (Fin.tail x)))

theorem tuple_bound (x : Fin n → N Ω) : ‖tuple x‖ ≤ ∏ i, ‖x i‖ := by
  induction n with
  | zero => rw [tuple,Finset.prod_of_isEmpty]; exact norm_dirac_le _
  | succ n ih =>
    rw [tuple,Fin.prod_univ_succ]
    refine (reindex_bound _ _ _).trans ((norm_product_le _ _).trans ?_)
    exact mul_le_mul_of_nonneg_left (ih (Fin.tail x)) (norm_nonneg _)

theorem tuple_add (x : Fin n → N Ω) (i : Fin n) (a b : N Ω) :
    tuple (update x i (a+b)) = tuple (update x i a) + tuple (update x i b) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp only [tuple,Fin.tail_update_zero,update_self,map_add,_root_.add_apply]
    | succ i =>
      simp only [tuple,Fin.tail_update_succ,update_of_ne i.succ_ne_zero.symm,ih,map_add]

theorem tuple_smul (x : Fin n → N Ω) (i : Fin n) (c : ℝ) (a : N Ω) :
    tuple (update x i (c • a)) = c • tuple (update x i a) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp only [tuple,Fin.tail_update_zero,update_self,map_smul,_root_.smul_apply]
    | succ i =>
      simp only [tuple,Fin.tail_update_succ,update_of_ne i.succ_ne_zero.symm,ih,map_smul]

def tensor (Ω : Type) [MeasurableSpace Ω] (n : ℕ) : N Ω [×n]→L[ℝ] N (Fin n → Ω) :=
  MultilinearMap.mkContinuous
    { toFun := tuple
      map_update_add' := by
        intro d
        rw [Subsingleton.elim d (instDecidableEqFin n)]
        exact tuple_add
      map_update_smul' := by
        intro d
        rw [Subsingleton.elim d (instDecidableEqFin n)]
        exact tuple_smul }
    1 (fun x => (tuple_bound x).trans_eq (one_mul _).symm)

theorem tensor_apply (x : Fin n → N Ω) : tensor Ω n x = tuple x := rfl

theorem norm_tensor_le (Ω : Type) [MeasurableSpace Ω] (n : ℕ) :
    ‖tensor Ω n‖ ≤ 1 :=
  MultilinearMap.mkContinuous_norm_le _ zero_le_one _

theorem tensor_dirac (x : Fin n → Ω) : tensor Ω n (fun i => dirac (x i)) = dirac x := by
  rw [tensor_apply]
  induction n with
  | zero => rw [tuple]; exact congrArg dirac (Subsingleton.elim _ _)
  | succ n ih =>
    rw [tuple]
    change reindex prepend measurable_prepend
      (product (dirac (x 0)) (tuple (fun i : Fin n => dirac (Fin.tail x i)))) = _
    rw [ih,product_dirac,reindex_dirac,prepend,Fin.cons_self_tail]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.N
end
