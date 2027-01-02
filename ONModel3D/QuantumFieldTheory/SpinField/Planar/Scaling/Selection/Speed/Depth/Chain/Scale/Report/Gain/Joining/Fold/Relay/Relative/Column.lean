module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Template.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Estimate the physical inner menu in the larger free cube without any charge for the length of the arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Letter (Sensor)
open Network
open Network.Eliminate (sampleMesh)
open Network.Flow.Mark (Book)
open TreeJet.Replace (word_bounded localize)
open Meet.Marker (word)
open Layout (Readout level wall)
open Restore (Resolved observation template)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {hν : IsFreeBoundaryState betaChi ν}
    {m N j B n i L l k : ℕ} {p : Site} {R ρ r : Spacing} {ε D η H C c : ℝ}
    {A κ : Type} [Fintype A] {K : Channel (width m) A}
    {P : Sensor A 0 L} {b : Book κ} {F : Flow.Frame κ}
    {g : Readout A ℝ m N j ρ} {h : Layout.Context K N j B n p R ρ F b ε r} {hi : i ≤ n}
    (d : Resolved hν h hi P g D η)
    (f : Readout A Direction m N j ρ)
    (hb : ∀ s, (b.scheme s).Bounded l H)

local notation "M" => wall L B R r i
local notation "T" => sampleMesh R M
local notation "α" => center 0 L p

include d hb in
theorem core (hD : 1 ≤ D) (he : 0 ≤ η) (hc : TreeJet.Replace.Cost C) (hC : 0 < C)
    (z : κ) (hk : M ≤ k) :
    prediction ((Short.inner hν R b.unit b.base b.left M z).val -
      (h.inside hi f g z).reading P α) k ≤ TreeJet.Replace.loss l H C D * η := by
  have hm := (h.plan.wall_pos L hi).trans_le hk
  obtain ⟨hl,hv⟩ := Layout.length_front hb z
  rw [Restore.inner_eq hν (b := b) d.covered]
  change prediction (_ - ∑ w : (b.inner z).support,
    b.inner z w.val • observation (h.front hi z w) P g) k ≤ _
  refine le_trans (TreeJet.Replace.signed_prediction
    (fun w => word_bounded (fun t _ => (d.front z w).original.local_bounded _ t))
    (fun w => (h.front hi z w).read.shifted_bounded P α _) hv
    (show 0 ≤ (l:ℝ) * (C * η * D^l) by positivity) ?_) (le_of_eq ?_)
  · intro w
    rw [Restore.observation_eq _ P T]
    exact inside_price (d.front z w) hD he hc hC hm (fun _ => d.small.trans hk)
      (fun t => (d.inside z w t).trans (Critical.Cut.box_subset (Nat.sub_le_sub_right hk 1)))
      ((Fintype.card_fin _).trans_le (hl w))
  unfold TreeJet.Replace.loss
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative
end
