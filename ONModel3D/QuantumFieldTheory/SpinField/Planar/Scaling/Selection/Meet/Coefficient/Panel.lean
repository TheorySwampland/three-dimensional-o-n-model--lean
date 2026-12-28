module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient.Log
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient.Constant
public import UniqueCFT.Lattice.Report.Bayes
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-! Joint forward and reverse series on a finite private report.
Both are defined before the perturbing law is chosen, and have
a common bound uniform in the alphabet and support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient

open UniqueCFT.Report Finset PowerSeries
open scoped Classical

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]

abbrev Operator (Ω Γ : Type) [Fintype Ω] [Fintype Γ] :=
  (Ω → ℝ) →L[ℝ] Γ → ℝ

def collect : (Γ → TestDual Ω) →L[ℝ] Operator Ω Γ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun f => ContinuousLinearMap.pi f
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem collect_norm : ‖collect (Ω := Ω) (Γ := Γ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun y =>
    ((f y).le_opNorm x).trans (mul_le_mul_of_nonneg_right (norm_le_pi_norm f y) (norm_nonneg _))

variable (q : Law Ω) (K : Ω → Law Γ)

def forward : FormalMultilinearSeries ℝ (Ω → ℝ) (Γ → ℝ) :=
  fun n => ContinuousMultilinearMap.pi fun y => cumulant (q.posterior K y) n

def backward : FormalMultilinearSeries ℝ (Ω → ℝ) (Operator Ω Γ) :=
  fun n => collect.compContinuousMultilinearMap
    (ContinuousMultilinearMap.pi fun y => row (q.posterior K y) n)

theorem forward_apply (n : ℕ) (L : Ω → ℝ) (y : Γ) :
    forward q K n (fun _ => L) y = coeff n (Taylor.logarithm (q.posterior K y) L) :=
  cumulant_diagonal _ n L

theorem backward_apply (n : ℕ) (L X : Ω → ℝ) (y : Γ) :
    backward q K n (fun _ => L) X y = coeff n (Taylor.response (q.posterior K y) L X) :=
  row_apply _ n L X

theorem forward_norm (n : ℕ) : ‖forward q K n‖ ≤ 3^n := by
  rw [forward,ContinuousMultilinearMap.opNorm_pi]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun _ => cumulant_norm _ n

theorem backward_norm (n : ℕ) : ‖backward q K n‖ ≤ 3^n := by
  rw [backward]
  refine le_trans (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _) ?_
  rw [ContinuousMultilinearMap.opNorm_pi]
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _) collect_norm) ?_
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun _ => row_norm _ n

theorem centered : forward q K 0 = 0 := by
  ext v y
  rfl

theorem identity (v : Fin 0 → Ω → ℝ) (X : Ω → ℝ) (y : Γ) :
    backward q K 0 v X y = (q.posterior K y).mean X :=
  base _ v X

theorem preserve (v : Fin 0 → Ω → ℝ) : backward q K 0 v 1 = 1 :=
  funext fun y => (identity q K v 1 y).trans ((q.posterior K y).mean_const _)

theorem cancel (n : ℕ) (v : Fin (n+1) → Ω → ℝ) :
    backward q K (n+1) v 1 = 0 :=
  funext fun _ => row_constant _ (Nat.succ_pos n) v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient
