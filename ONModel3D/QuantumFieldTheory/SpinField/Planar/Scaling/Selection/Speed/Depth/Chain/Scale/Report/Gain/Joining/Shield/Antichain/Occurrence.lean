module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Chart

/-! Every prescribed finite cylinder occurs eventually on the same growing experiment. Its support is exactly the set of stopped sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw

open Finset Filter
open scoped Classical Topology
open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Translation (Tilt Positive)
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {B : Type} {m i j n N R : ℕ} {S : Finset Site}

variable {L : Experiment.Layout m}

theorem sites_single (h : ∀ z ∈ S, (i,z) ∈ L.nodes) : Stop.sites (single h) i = S := by
  ext z
  rw [Stop.sites_iff]
  constructor
  · rintro ⟨v,hv,he⟩
    obtain ⟨w,_,hw⟩ := mem_image.mp hv
    have hz : w.val = v.val.2 := congrArg L.slot hw
    rw [he] at hz
    change w.val = z at hz
    rw [← hz]
    exact w.property
  exact fun hz => ⟨⟨(i,z),h _ hz⟩,stamp_mem h ⟨z,hz⟩,rfl⟩

open StatisticalMechanics (eventually_subset_box)
open Experiment.Layout (mem_tiers)
variable [MeasurableSpace B] {T : ℕ → Tilt (Word B m)} {R₀ : ℕ → ℕ}

theorem occurs (T : ℕ → Tilt (Word B m)) (hr : Tendsto R₀ atTop atTop)
    (i : ℕ) (hs : S ⊆ box N) :
    ∀ᶠ n in atTop, (∀ z ∈ S, (i,z) ∈ (charts (T n) (R₀ n) n).nodes) ∧
      box (Precision.window m N i) ⊆ box (R₀ n) := by
  filter_upwards [eventually_ge_atTop i,
    hr.eventually (eventually_subset_box (box (Experiment.reach m i N))),
    hr.eventually (eventually_subset_box (box (Precision.window m N i)))] with n hn hh hw
  exact ⟨fun _ hz => mem_tiers.mpr ⟨hn,Experiment.Layout.covered (hh.trans subset_union_right) (hs hz)⟩,hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
