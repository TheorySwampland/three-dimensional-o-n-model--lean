module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Product
import Mathlib.Tactic.FinCases

/-! On one input the dependent tensor is the image by
the constant one-tuple map, for every normal functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Network.Flow.Slot (price price_pos Mass Local ValidLocal)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y : Finset Site} {n : ℕ}

open Letter.Period.Magnetic.Placement (stack empty)
open Function

variable {T : Type} [MeasurableSpace T]

def tupleOne (x : T) : Fin 1 → T := fun _ => x

theorem measurable_tupleOne : Measurable (tupleOne (T := T)) :=
  measurable_pi_iff.mpr fun _ => measurable_id

theorem tensor_one (a : Fin 1 → T) (μ : N T) :
    tensor (α := fun _ => T) a (fun _ => μ) = N.reindex tupleOne measurable_tupleOne μ := by
  apply N.ext
  intro f
  change N.eval _ (N.reindex diagonal measurable_diagonal
    (N.tensor (Fin 1 → T) 1 (fun i => fill a i μ))) f = _
  rw [N.eval_reindex,N.tensor_apply,N.tuple,N.eval_reindex,N.eval_product,N.tuple,
    fill,N.eval_reindex,N.eval_reindex]
  refine congrArg (N.eval _ μ) (Network.Table.ext fun x => ?_)
  rw [N.pre_apply,N.average_apply,N.eval_dirac,N.slice_apply,N.pre_apply,N.pre_apply,N.pre_apply]
  apply congrArg f
  funext i
  rw [Subsingleton.elim i 0]
  simp only [tupleOne,diagonal,N.prepend,Fin.cons_zero,update_self]

theorem stack_one (w : Fin 1 → Flow.Family) : stack w = w 0 := by
  rw [stack,stack]
  change (⟨(w 0).1,Fin.append (w 0).2 Fin.elim0⟩ : Flow.Family) = w 0
  rw [Fin.append_elim0]
  rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support
end
