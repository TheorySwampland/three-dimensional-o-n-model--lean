module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Stop

/-! Fixed interior point probabilities suffice for all single-level tests required by the marked box theorem. The support and the envelope are independent of the choice of nodes. -/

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

variable [MeasurableSpace B]
    {T : ℕ → Tilt (Word B m)} {r₀ : ℕ → ℕ}
    (C : ℕ → Course F B m n u r H δ)
    (O : ∀ j, ContinuousMultilinearMap ℝ (fun _ : ↥(box (r₀ j)) => E) ℝ)
    (G : ∀ j, ↥(box (r₀ j)) → B → E) (P : ℕ → Rules B m)

theorem close_of_pins (q : Law B) (hz : ∀ᶠ j in atTop, (T j).zone ⊆ box (r₀ j))
    (hr : Tendsto r₀ atTop atTop) (i : ℕ) (hS : S ⊆ box R)
    (f : Words B S → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hp : ∀ p, Tendsto (fun j => pinError (C j) (O j) (G j)
      (Joining.Precision.window m R i) p) atTop (𝓝 0)) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∀ h : ∀ y ∈ S, (i,y) ∈ (charts (T j) (r₀ j) j).nodes,
        let w := central (s := r₀ j) (P j) (single_node h) (testAt h f)
        |valuation (O j) (G j) w / valuation (O j) (G j) (fun _ => 1) -
          (C j).source (box (r₀ j)) w / (C j).source (box (r₀ j)) (fun _ => 1)| ≤ u j := by
  let M := Joining.Precision.window m R i
  refine ⟨fun j => ∑ p, |pinError (C j) (O j) (G j) M p|,?_,?_⟩
  · simpa only [abs_zero,sum_const_zero] using
      tendsto_finsetSum univ (fun p _ => (hp p).abs)
  filter_upwards [hz,hr.eventually (eventually_subset_box (box M))] with j hj hb h
  exact stopped_bound (C j) (O j) (G j) (P j) q h hS hj hb hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
