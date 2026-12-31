module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Tensor

/-! Apply the same measurable change of variables to
each coordinate of a tuple of normal functionals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support

open Filter
open scoped Topology


open MeasureTheory Network Function
open Letter.Period.Magnetic (N)
variable {n : ℕ}
variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (f : Ω → Λ) (hf : Measurable f)

theorem measurable_post (hf : Measurable f) :
    Measurable (fun x : Fin n → Ω => f ∘ x) :=
  measurable_pi_iff.mpr fun i => hf.comp (measurable_pi_apply i)

theorem tuple_post (x : Fin n → N Ω) :
    N.tuple (fun i => N.reindex f hf (x i)) =
      N.reindex (fun y => f ∘ y) (measurable_post f hf) (N.tuple x) := by
  induction n with
  | zero =>
    rw [N.tuple,N.tuple,N.reindex_dirac]
    exact congrArg N.dirac (funext fun i => Fin.elim0 i)
  | succ n ih =>
    have ht : Fin.tail (fun i => N.reindex f hf (x i)) =
        fun i => N.reindex f hf (Fin.tail x i) := rfl
    rw [N.tuple,N.tuple,ht,ih]
    apply N.ext
    intro u
    simp only [N.eval_reindex,N.eval_product]
    apply congrArg (N.eval _ (x 0))
    refine Table.ext fun y => ?_
    simp only [N.pre_apply,N.average_apply,N.eval_reindex]
    apply congrArg (N.eval _ (N.tuple (Fin.tail x)))
    refine Table.ext fun w => ?_
    simp only [N.pre_apply,N.slice_apply,N.prepend,Fin.comp_cons]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support
end
