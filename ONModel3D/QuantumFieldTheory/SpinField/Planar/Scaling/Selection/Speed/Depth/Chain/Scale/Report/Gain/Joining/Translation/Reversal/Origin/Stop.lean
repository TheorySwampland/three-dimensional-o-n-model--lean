module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Pin

/-! The central stopped test is uniformly bounded and only its fixed descendants can contribute to the discrepancy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow
open Filter
open Shield.Frontier.Letter.Physical.TreeLaw.Stop (Course)
open Joining.Precision.Circuit.Roster (Words)
open Joining.Precision.Chart (valuation pull)
open Recovery.Letter (Word)
open scoped Classical Topology

variable {κ B : Type} [Fintype B] {F : Frame κ} {M N i : ℕ}
    {u r H δ : ℝ} {m n : ℕ}
    (C : Course F B m n u r H δ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : ContinuousMultilinearMap ℝ (fun _ : ↥(box N) => E) ℝ)
    (G : ↥(box N) → B → E)

open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Physical
open Shield.Frontier.Letter.Physical.TreeLaw
open Joining.Precision.Circuit
open StatisticalMechanics (eventually_subset_box)
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable [Nonempty B] {R : ℕ} {S : Finset Site} (K : Rules B m)

set_option maxHeartbeats 1100000

omit [Nonempty B] in
theorem fixed_bound (hS : S ⊆ box R) {f : Words B S → ℝ} (hf : ∀ x, |f x| ≤ 1) (i : ℕ)
    (x : Word B (Joining.Precision.window m R i)) :
    |Cylinder.read K (Joining.Precision.inside hS f) i x| ≤ 1 := by
  cases i with
  | zero => exact hf _
  | succ j =>
    rw [Cylinder.read]
    exact Law.abs_mean_bound _ fun _ => hf _

variable [MeasurableSpace B]
    {T : Tilt (Word B m)} {j : ℕ}

theorem stopped_bound (q : Law B) (h : ∀ y ∈ S, (i,y) ∈ (charts T N j).nodes)
    (hS : S ⊆ box R) (hz : T.zone ⊆ box N)
    (hv : box (Joining.Precision.window m R i) ⊆ box N)
    {f : Words B S → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    |difference C O G (central K (single_node h) (testAt h f))| ≤
      ∑ p, |pinError C O G (Joining.Precision.window m R i) p| := by
  rw [central_fixed h q K f hS Experiment.Layout.regular_forest (interior_chart hz _) hv]
  exact pin_bound C O G hv (fixed_bound K hS hf i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
