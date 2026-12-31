module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Positivity

/-! Bounded arrays over arbitrary sites or supports, with
a different graph space allowed in each slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle

open Filter
open scoped Topology


open scoped ENNReal
variable {ι : Type} {F : ι → Type} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {C : ℝ}

abbrev Section (F : ι → Type) [∀ i, NormedAddCommGroup (F i)] := lp F ∞

abbrev Sheet (ι E : Type) [NormedAddCommGroup E] := Section (fun _ : ι => E)

def get (F : ι → Type) [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] (i : ι) :
    Section F →L[ℝ] F i := lp.evalCLM ℝ F ∞ i

theorem get_norm (i : ι) : ‖get F i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero x i

def pack (x : ∀ i, F i) (hx : ∀ i, ‖x i‖ ≤ C) : Section F :=
  ⟨x,memℓp_infty ⟨C,by rintro _ ⟨i,rfl⟩; exact hx i⟩⟩

omit [∀ i, NormedSpace ℝ (F i)] in
theorem pack_bound (hC : 0 ≤ C) (x : ∀ i, F i) (hx : ∀ i, ‖x i‖ ≤ C) :
    ‖pack x hx‖ ≤ C := lp.norm_le_of_forall_le hC hx

variable (f : ∀ i, E →L[ℝ] F i) (hC : 0 ≤ C) (hf : ∀ i, ‖f i‖ ≤ C)

def linear : E →L[ℝ] Section F :=
  LinearMap.mkContinuous
    { toFun := fun x => pack (fun i => f i x) (fun i => (f i).le_of_opNorm_le (hf i) x)
      map_add' := fun x y => lp.ext (funext fun i => map_add (f i) x y)
      map_smul' := fun c x => lp.ext (funext fun i => map_smul (f i) c x) }
    C (fun x => pack_bound (mul_nonneg hC (norm_nonneg x)) _ (fun i => (f i).le_of_opNorm_le (hf i) x))

theorem linear_apply (x : E) (i : ι) : linear f hC hf x i = f i x := rfl

theorem norm_linear : ‖linear f hC hf‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun x =>
    lp.norm_le_of_forall_le (mul_nonneg hC (norm_nonneg x)) fun i =>
      (f i).le_of_opNorm_le (hf i) x

def repeatAlong (σ : ι → ι) (A : E →L[ℝ] U) : Sheet ι E →L[ℝ] Sheet ι U :=
  linear (fun i => A.comp (get (fun _ => E) (σ i))) (norm_nonneg A) fun _ =>
    (A.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) (get_norm _))

theorem repeat_apply (σ : ι → ι) (A : E →L[ℝ] U) (x : Sheet ι E) (i : ι) :
    repeatAlong σ A x i = A (x (σ i)) := rfl

theorem repeat_bound (σ : ι → ι) (A : E →L[ℝ] U) : ‖repeatAlong σ A‖ ≤ ‖A‖ :=
  norm_linear _ _ _


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle
end
