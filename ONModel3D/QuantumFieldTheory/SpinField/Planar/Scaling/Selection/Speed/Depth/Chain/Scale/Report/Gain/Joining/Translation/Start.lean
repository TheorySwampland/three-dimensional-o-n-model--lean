module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Close
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Use the exact microscopic trial to start the retained histories. The root budget of the first layer counts a single weight at each site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach

open Finset Filter Shield.Frontier.Letter
open Real (exp log)
open Joining.Precision.Partition (next count_next added_next free free_disjoint)
open scoped Classical Topology

open Reference Reflect.Readout

variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
    {T : Translation.Tilt A} {t : ℂ} {f : Test A} {m n L : ℕ} {B c u : ℝ}
    {G : Mesh Site} {R : Register Site}

theorem single_budget (S : Finset Site) (x : Site) (t : ℂ) :
    ∑ i ∈ S with x ∈ ({i} : Finset Site), ‖t‖ * exp 2 ≤ exp 2 * ‖t‖ := by
  rw [mul_comm (exp _)]
  by_cases hx : x ∈ S
  · have he : S.filter (fun i => x ∈ ({i} : Finset Site)) = {x} := by
      ext
      simp only [mem_filter,mem_singleton]
      grind
    rw [he,sum_singleton]
  have he : S.filter (fun i => x ∈ ({i} : Finset Site)) = ∅ := by
    ext
    simp only [mem_filter,mem_singleton,notMem_empty]
    grind
  rw [he,sum_empty]
  positivity

theorem start (hf : Reads T.zone f) (hn : 0 < n) (hL : G.Capacity L)
    (hu : exp 2 * ‖t‖ ≤ u) (p : Site → Site) (g : Finset Site → ℂ)
    (h : ∀ V ⊆ T.zone,
      Attached (G.neighbors T.zone (fun i => {i})) (G.hits T.zone (fun i => {i}) (R.current 0)) V →
      Layers m n L B c u 1 (Joining.Precision.Partition.next R 0 (V.biUnion fun i => {p i}))
        (observe T t f (choice T t V * sheet T t (remote T G (R.current 0) V))) (g V)) :
    Layers m n L B c u 0 R (T.mean ∅ f t)
      (retained G T.zone (fun i => {i}) (R.current 0) (fun _ => t) g m 0) := by
  rw [original T t f hf]
  refine .step (Y := fun i => {p i}) (d := fun _ => 1) hn hL
    (by simp) (by simp) (fun x => ?_) (fun V hv ha => ?_)
  · simp only [Nat.cast_one,mul_one,pow_zero]
    refine le_trans (le_of_eq ?_) ((single_budget T.zone x t).trans hu)
    refine sum_congr ?_ (fun _ _ => rfl)
    ext
    simp only [mem_filter,mem_singleton]
  rw [first]
  convert h V hv ha using 1
  apply congrArg (Joining.Precision.Partition.next R 0)
  ext
  simp only [mem_biUnion]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach
end
