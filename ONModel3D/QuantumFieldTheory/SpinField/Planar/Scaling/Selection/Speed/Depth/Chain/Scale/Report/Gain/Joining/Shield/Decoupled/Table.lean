module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normal.Closed
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Data.Nat.Pairing

/-! A pointwise convergent sequence of measurable linear tests stays measurable on points and determines the limit on every normal measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Filter MeasureTheory Network
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω]

theorem tested_limit {f : ℕ → N Ω → ℝ} {g : N Ω → ℝ}
    (hf : ∀ n, Tested (f n))
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) : Tested g := by
  choose T hT using hf
  let A := fun n => Tested.embedding Ω (T n)
  have ht (x : N Ω) : Tendsto (fun n => A n x) atTop (𝓝 (g x)) := by
    exact (h x).congr' (Eventually.of_forall fun n => hT n x)
  obtain ⟨C,hC⟩ := banach_steinhaus (g := A) (fun x => by
    obtain ⟨B,hB⟩ := (ht x).norm.bddAbove_range
    exact ⟨B,fun n => hB (Set.mem_range_self n)⟩)
  have hb (n) : ‖T n‖ ≤ C := ((Tested.embedding Ω).norm_map (T n)).symm.le.trans (hC n)
  let a := fun x => g (N.dirac x)
  have ha (x : Ω) : Tendsto (fun n => T n x) atTop (𝓝 (a x)) := ht (N.dirac x)
  have hm : Measurable a := measurable_of_tendsto_metrizable
    (fun n => Table.measurable (T n)) (tendsto_pi_nhds.mpr ha)
  have hu (x : Ω) : ‖a x‖ ≤ C := le_of_tendsto' (ha x).norm
    (fun n => (Table.norm_eval_le (T n) x).trans (hb n))
  refine ⟨Table.ofBound _ hm C hu,fun x => tendsto_nhds_unique (ht x) ?_⟩
  exact N.bounded_convergence x hb ha

theorem tested_sum {f : ℕ × ℕ → N Ω → ℝ} (hf : ∀ n, Tested (f n))
    (h : ∀ x, Summable (fun n => f n x)) :
    Tested (fun x => ∑' n, f n x) := by
  let e := Nat.pairEquiv.symm
  apply tested_limit (f := fun n x => ∑ k ∈ Finset.range n, f (e k) x)
  · exact fun n => Tested.sum _ (P := fun k => f (e k)) (fun k => hf _)
  intro x
  have hs : Summable (fun k => f (e k) x) := e.summable_iff.mpr (h x)
  rw [← e.tsum_eq (fun n => f n x)]
  exact hs.hasSum.tendsto_sum_nat

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
