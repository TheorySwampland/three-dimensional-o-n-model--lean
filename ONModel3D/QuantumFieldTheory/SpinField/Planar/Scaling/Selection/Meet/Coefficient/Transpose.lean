module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient.Panel
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! The law coordinates of a finite Bayes row. The constant
coefficient transports the next law exactly to the fine law,
and every positive coefficient takes values of zero total mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient

open UniqueCFT.Report Finset
open scoped Classical

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]

scoped instance : ContinuousAdd (TestDual Γ →L[ℝ] TestDual Ω) :=
  (inferInstance : IsTopologicalAddGroup (TestDual Γ →L[ℝ] TestDual Ω)).toContinuousAdd

scoped instance : NormedAddCommGroup (TestDual Γ →L[ℝ] TestDual Ω) :=
  ContinuousLinearMap.toNormedAddCommGroup

scoped instance : NormedSpace ℝ (TestDual Γ →L[ℝ] TestDual Ω) :=
  ContinuousLinearMap.toNormedSpace

def transpose : Operator Ω Γ →L[ℝ] TestDual Γ →L[ℝ] TestDual Ω :=
  (ContinuousLinearMap.compL ℝ (Ω → ℝ) (Γ → ℝ) ℝ).flip

theorem transpose_norm : ‖transpose (Ω := Ω) (Γ := Γ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro d
  exact (d.opNorm_comp_le f).trans_eq (mul_comm _ _)

variable (q : Law Ω) (K : Ω → Law Γ)

def mean : TestDual Ω := ∑ x, q.mass x • evaluation x

theorem mean_apply (X : Ω → ℝ) : mean q X = q.mean X := by
  rw [mean,_root_.sum_apply]
  rfl

theorem mean_norm : ‖mean q‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro X
  rw [mean_apply,Real.norm_eq_abs,one_mul]
  exact q.abs_mean_bound fun x => (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm X x)

theorem mean_one : mean q 1 = 1 := (mean_apply q 1).trans (q.mean_const _)

def reverse : FormalMultilinearSeries ℝ (Ω → ℝ) (TestDual Γ →L[ℝ] TestDual Ω) :=
  fun n => transpose.compContinuousMultilinearMap (backward q K n)

theorem reverse_apply (n : ℕ) (v : Fin n → Ω → ℝ) (d : TestDual Γ) (X : Ω → ℝ) :
    reverse q K n v d X = d (backward q K n v X) := rfl

theorem reverse_norm (n : ℕ) : ‖reverse q K n‖ ≤ 3^n := by
  unfold reverse
  refine le_trans (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _) ?_
  exact (mul_le_of_le_one_left (norm_nonneg (backward q K n)) transpose_norm).trans
    (backward_norm q K n)

theorem recover (v : Fin 0 → Ω → ℝ) :
    reverse q K 0 v (mean (q.bind K)) = mean q := by
  ext X
  rw [reverse_apply,mean_apply,mean_apply]
  have he : backward q K 0 v X = fun y => (q.posterior K y).mean X :=
    funext (identity q K v X)
  rw [he,q.posterior_average]

theorem preserve_mass (v : Fin 0 → Ω → ℝ) (d : TestDual Γ) : reverse q K 0 v d 1 = d 1 := by
  rw [reverse_apply,preserve q K v]

theorem cancel_mass (n : ℕ) (v : Fin (n+1) → Ω → ℝ) (d : TestDual Γ) :
    reverse q K (n+1) v d 1 = 0 := by
  rw [reverse_apply,cancel,map_zero]

def feedback : (Ω → ℝ) →L[ℝ] TestDual Ω :=
  (ContinuousLinearMap.apply ℝ (TestDual Ω) (mean (q.bind K))).comp
    (continuousMultilinearCurryFin1 ℝ (Ω → ℝ) (TestDual Γ →L[ℝ] TestDual Ω) (reverse q K 1))

theorem feedback_apply (L X : Ω → ℝ) :
    feedback q K L X = (q.bind K).mean fun y =>
      (q.posterior K y).mean (fun x => X x * L x) -
        (q.posterior K y).mean X * (q.posterior K y).mean L := by
  change reverse q K 1 (Fin.snoc 0 L) (mean (q.bind K)) X = _
  have he : (Fin.snoc (α := fun _ : Fin 1 => Ω → ℝ) 0 L) = fun _ => L := by
    funext i
    rw [show i = 0 from Fin.eq_zero i]
    rfl
  rw [he]
  rw [reverse_apply,mean_apply]
  exact congrArg (q.bind K).mean (funext fun y => tangent (q.posterior K y) L X)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient
