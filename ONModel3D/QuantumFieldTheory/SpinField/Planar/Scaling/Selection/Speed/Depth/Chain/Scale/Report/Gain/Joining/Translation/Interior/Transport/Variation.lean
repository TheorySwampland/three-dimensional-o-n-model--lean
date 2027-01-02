module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Transport.Derivative

/-! Product rule for the currently unvisited list. Every summand changes one letter while keeping precisely the same order at all other places. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Network Network.Flow Finset MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Support (Fiber Space)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X V : Finset Site} {t : ℝ}
    {x : Site} {z : ℝ → Space F v r {x}} {z' : Space F v r {x}}
    {f : ℝ → Table.Map (Fiber F u r X)} {f' : Table.Map (Fiber F u r X)}
    {U : ℝ → ∀ i : ↥V, Space F v r {i.val}} {U' : ∀ i : ↥V, Space F v r {i.val}}
    {l : List ↥V}

set_option maxHeartbeats 1100000

theorem collect_deriv (a χ : Wide)
    (hU : ∀ i, HasDerivAt (fun s => U s i) (U' i) t) (hf : HasDerivAt f f' t)
    (hn : l.Nodup) :
    HasDerivAt (fun s => collect a χ (U s) l (f s))
      ((∑ i ∈ l.toFinset, collect a χ (Function.update (U t) i (U' i)) l (f t)) +
        collect a χ (U t) l f') t := by
  induction l generalizing f f' with
  | nil =>
    rw [List.toFinset_nil,sum_empty,zero_add]
    exact hf
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    have h := ih (load_deriv a χ (hU i) hf) hl
    rw [List.toFinset_cons,sum_insert (mt List.mem_toFinset.mp hi),
      collect_cons,Function.update_self,collect_absent (U t) a χ hi,add_assoc,add_left_comm]
    rw [map_add,← add_assoc] at h
    have hj (j : ↥V) (hjl : j ∈ l.toFinset) :
        collect a χ (Function.update (U t) j (U' j)) (i::l) (f t) =
          collect a χ (Function.update (U t) j (U' j)) l (loadLetter a χ (U t i) (f t)) := by
      have he : i ≠ j := fun hij => hi (hij.symm ▸ List.mem_toFinset.mp hjl)
      rw [collect_cons,Function.update_of_ne he]
    rw [Finset.sum_congr rfl hj,← add_assoc]
    exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
