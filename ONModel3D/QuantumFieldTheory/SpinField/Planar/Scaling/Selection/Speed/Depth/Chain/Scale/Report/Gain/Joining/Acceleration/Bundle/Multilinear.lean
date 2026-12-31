module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Linear
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Analytic.Basic

/-! A bounded family of coefficient maps defines a single
coefficient with values in the space of bounded arrays. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle

open Filter
open scoped Topology


open scoped ENNReal
variable {ι : Type} {F : ι → Type} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {C : ℝ}

variable {n : ℕ} (f : ∀ i, E [×n]→L[ℝ] F i) (hC : 0 ≤ C) (hf : ∀ i, ‖f i‖ ≤ C)

include hf in
theorem estimate (x : Fin n → E) (i : ι) :
    ‖f i x‖ ≤ C * ∏ j, ‖x j‖ :=
  ((f i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hf i)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _))

def multi : E [×n]→L[ℝ] Section F :=
  MultilinearMap.mkContinuous
    { toFun := fun x => pack (fun i => f i x) (estimate f hf x)
      map_update_add' := fun x j a b => lp.ext (funext fun i => (f i).map_update_add x j a b)
      map_update_smul' := fun x j c a => lp.ext (funext fun i => (f i).map_update_smul x j c a) }
    C (fun x => pack_bound (mul_nonneg hC (Finset.prod_nonneg fun _ _ => norm_nonneg _)) _ (estimate f hf x))

theorem multi_apply (x : Fin n → E) (i : ι) : multi f hC hf x i = f i x := rfl

theorem norm_multi : ‖multi f hC hf‖ ≤ C :=
  ContinuousMultilinearMap.opNorm_le_bound hC fun x =>
    lp.norm_le_of_forall_le (mul_nonneg hC (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      (estimate f hf x)

variable (g : ∀ i, FormalMultilinearSeries ℝ E (F i)) (hg : ∀ i n, ‖g i n‖ ≤ C^n)

def collect : FormalMultilinearSeries ℝ E (Section F) :=
  fun n => multi (fun i => g i n) (pow_nonneg hC n) (fun i => hg i n)

theorem collect_apply (n : ℕ) (x : Fin n → E) (i : ι) :
    collect hC g hg n x i = g i n x := rfl

theorem collect_bound (n : ℕ) : ‖collect hC g hg n‖ ≤ C^n :=
  norm_multi _ _ _


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle
end
