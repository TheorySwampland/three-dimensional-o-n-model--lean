module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Natural

/-! Identify the dependent tensor of equal source spaces with the ordinary tuple law. The measurable maps may depend on the site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Network MeasureTheory Function
open Letter.Period.Magnetic (N)
open Acceleration.Support (fill tensor diagonal measurable_diagonal send measurable_send)
open scoped Classical

variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] {n : ℕ}

theorem tuple_map (f : Fin n → Ω → Λ) (hf : ∀ i, Measurable (f i)) (x : Fin n → N Ω) :
    N.tuple (fun i => N.reindex (f i) (hf i) (x i)) =
      N.reindex (send f) (measurable_send f hf) (N.tuple x) := by
  induction n with
  | zero =>
    rw [N.tuple,N.tuple,N.reindex_dirac]
    exact congrArg N.dirac (funext fun i => Fin.elim0 i)
  | succ n ih =>
    let hf' : ∀ i, Measurable (Fin.tail f i) := fun i => hf i.succ
    have ht : Fin.tail (fun i => N.reindex (f i) (hf i) (x i)) =
        fun i => N.reindex (Fin.tail f i) (hf' i) (Fin.tail x i) := rfl
    rw [N.tuple,N.tuple,ht,ih (Fin.tail f) hf' (Fin.tail x)]
    apply N.ext
    intro u
    simp only [N.eval_reindex,N.eval_product]
    refine congrArg (N.eval _ (x 0)) (Table.ext fun y => ?_)
    simp only [N.pre_apply,N.average_apply,N.eval_reindex]
    refine congrArg (N.eval _ (N.tuple (Fin.tail x))) (Table.ext fun w => ?_)
    simp only [N.pre_apply,N.slice_apply,N.prepend]
    apply congrArg u
    funext i
    cases i using Fin.cases with
    | zero => simp only [send,Fin.cons_zero]
    | succ i => simp only [send,Fin.cons_succ,Fin.tail]

theorem tensor_tuple (a : Fin n → Ω) (x : Fin n → N Ω) :
    tensor (α := fun _ => Ω) a x = N.tuple x := by
  change N.reindex diagonal measurable_diagonal (N.tuple (fun i =>
    N.reindex (update a i) (measurable_update a) (x i))) = _
  rw [tuple_map (fun i => update a i) (fun _ => measurable_update a)]
  apply N.ext
  intro u
  rw [N.eval_reindex,N.eval_reindex]
  refine congrArg (N.eval _ (N.tuple x)) (Table.ext fun w => ?_)
  rw [N.pre_apply,N.pre_apply]
  apply congrArg u
  funext i
  simp only [diagonal,send,update_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
