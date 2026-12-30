module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure

/-! Image of a normal functional under a measurable reindexing
of the labels. The reindexing may identify points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.N

open Filter MeasureTheory Network
open scoped Topology

variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {Y : Type} [MeasurableSpace Y] (f : Ω → Λ) (hf : Measurable f)

def pre : Table.Map Λ →L[ℝ] Table.Map Ω :=
  pull f (fun _ => 1) hf measurable_const zero_le_one (fun _ => abs_one.le)

@[simp] theorem pre_apply (u : Table.Map Λ) (x : Ω) : pre f hf u x = u (f x) := by
  rw [pre,pull_apply,one_mul]

def reindex : N Ω →L[ℝ] N Λ :=
  push f (fun _ => 1) hf measurable_const zero_le_one (fun _ => abs_one.le)

theorem norm_reindex_le : ‖reindex f hf‖ ≤ 1 :=
  norm_push_le f (fun _ => 1) hf measurable_const zero_le_one (fun _ => abs_one.le)

theorem reindex_bound (μ : N Ω) : ‖reindex f hf μ‖ ≤ ‖μ‖ :=
  ((reindex f hf).le_of_opNorm_le (norm_reindex_le f hf) μ).trans_eq (one_mul _)

@[simp] theorem eval_reindex (μ : N Ω) (u : Table.Map Λ) :
    eval Λ (reindex f hf μ) u = eval Ω μ (pre f hf u) := rfl

@[simp] theorem reindex_dirac (x : Ω) : reindex f hf (dirac x) = dirac (f x) := by
  apply N.ext
  intro u
  rw [eval_reindex,eval_dirac,pre_apply,eval_dirac]

theorem reindex_comp (g : Λ → Y) (hg : Measurable g) (μ : N Ω) :
    reindex g hg (reindex f hf μ) = reindex (g ∘ f) (hg.comp hf) μ := by
  apply N.ext
  intro u
  rw [eval_reindex,eval_reindex,eval_reindex]
  exact congrArg (eval Ω μ) (Table.ext fun x => by simp)

theorem reindex_id (μ : N Ω) : reindex id measurable_id μ = μ := by
  apply N.ext
  intro u
  rw [eval_reindex]
  exact congrArg (eval Ω μ) (Table.ext fun x => by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.N
end
