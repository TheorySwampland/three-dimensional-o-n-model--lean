module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick.Tree
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick.Euler

/-! Repeat each direction n times before proceeding to the next
one. Commutation identifies the limiting update with the Wick
exponential of the sum of the column covariances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick

open Filter NormedSpace
open scoped Topology
open scoped ComplexConjugate
variable {I : Type} [DecidableEq I] [Fintype I]

scoped instance operatorRat (I : Type) [Fintype I] : NormedAlgebra ℚ (Operator I) :=
  NormedAlgebra.restrictScalars ℚ ℝ _

omit [DecidableEq I] in
theorem scaled_mul (A B : Operator I) (x y : ℂ) :
    (x • A) * (y • B) = (x*y) • (A*B) := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [mul_apply_eq_comp,smul_apply,map_smul,smul_smul]
  rw [mul_comm]

omit [DecidableEq I] in
theorem commute_scaled {A B : Operator I} (h : Commute A B) (x y : ℂ) :
    Commute (x • A) (y • B) := by
  rw [Commute,SemiconjBy,scaled_mul,scaled_mul,h.eq,mul_comm x]

theorem first_first (d e : I → ℂ) : Commute (first d) (first e) :=
  Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
    commute_scaled (left_left i j) _ _

theorem first_second (d e : I → ℂ) : Commute (first d) (second e) :=
  Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
    commute_scaled (left_right i j) _ _

theorem second_second (d e : I → ℂ) : Commute (second d) (second e) :=
  Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
    commute_scaled (right_right i j) _ _

theorem rank_commute (v w : I → ℂ) : Commute (rank v) (rank w) :=
  ((first_first _ _).mul_right (first_second _ _)).mul_left
    ((first_second _ _).symm.mul_right (second_second _ _))

def matrix (L : List (I → ℂ)) := (L.map rank).sum

theorem matrix_commute (v : I → ℂ) (L : List (I → ℂ)) : Commute (rank v) (matrix L) := by
  induction L with
  | nil => exact Commute.zero_right _
  | cons w L ih => exact (rank_commute v w).add_right ih

def cycle (L : List (I → ℂ)) (n : ℕ) := L.flatMap fun v => List.replicate n v

theorem run_append (r : ℝ) (L T : List (I → ℂ)) :
    run r (L++T) = run r T * run r L := by
  induction L with
  | nil => rw [List.nil_append,run,mul_one]
  | cons v L ih => rw [List.cons_append,run,ih,run,mul_assoc]

theorem run_replicate (r : ℝ) (v : I → ℂ) (n : ℕ) :
    run r (List.replicate n v) = tick r v ^ n := by
  induction n with
  | zero => rw [List.replicate_zero,run,pow_zero]
  | succ n ih => rw [List.replicate_succ,run,ih,pow_succ]

theorem tendsto_cycle (L : List (I → ℂ)) :
    Tendsto (fun n : ℕ => run √n (cycle L n)) atTop (𝓝 (exp (matrix L))) := by
  induction L with
  | nil => simpa only [matrix,cycle,List.flatMap_nil,List.map_nil,List.sum_nil,
      exp_zero,run] using (tendsto_const_nhds (x := (1 : Operator I)) (f := atTop (α := ℕ)))
  | cons v L ih =>
    rw [show matrix (v::L) = rank v + matrix L from rfl,add_comm,
      exp_add_of_commute (matrix_commute v L).symm]
    refine (ih.mul (euler (rank v))).congr' (Eventually.of_forall fun n => ?_)
    simp only [cycle,List.flatMap_cons,run_append,run_replicate,tick,Real.sq_sqrt (Nat.cast_nonneg _)]

omit [DecidableEq I] in
theorem growth_cycle (L : List (I → ℂ)) :
    Tendsto (fun n : ℕ => growth √n (cycle L n)) atTop
      (𝓝 ((L.map fun v => Real.exp (expense v)).prod)) := by
  induction L with
  | nil => simp [growth,cycle]
  | cons v L ih =>
    rw [List.map_cons,List.prod_cons]
    refine ((Real.tendsto_one_add_div_pow_exp (expense v)).mul ih).congr'
      (Eventually.of_forall fun n => ?_)
    simp only [cycle,List.flatMap_cons,growth,List.map_append,List.map_replicate,List.prod_append,
      List.prod_replicate,Real.sq_sqrt (Nat.cast_nonneg _),div_eq_inv_mul]

omit [Fintype I] [DecidableEq I] in
theorem budget_cycle (L : List (I → ℂ)) {n : ℕ} (hn : 0 < n) (i j : I) :
    budget √n (cycle L n) i j = (L.map (fun v => ‖v i‖*‖v j‖)).sum := by
  induction L with
  | nil => simp [cycle,budget]
  | cons v L ih =>
    simp only [cycle,List.flatMap_cons,budget,List.map_append,List.sum_append,List.map_replicate,
      List.sum_replicate,nsmul_eq_mul,Real.sq_sqrt (Nat.cast_nonneg _),
      mul_inv_cancel_left₀ (by positivity : (n:ℝ) ≠ 0),List.map_cons,List.sum_cons] at *
    rw [ih]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick
end
