module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Profile

/-! The ordinary and mixed posterior estimates apply at the same reporting threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology


open Critical
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Joining.Passage (ComparisonData)
open Selection.Letter.Packet.Field (Model)
open Actual.Bridge (TracedAdmits TracedData level)

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m L : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {ν : ProbabilityMeasure Ω}
    {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Layers A}
    {R S a : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096


theorem reduce (h : Update.Ring.Physical ν η) (hd : δ ≤ η) :
    Update.Ring.Physical ν δ := by
  intro m d k hk e he D
  obtain ⟨ρ,hρ,hr⟩ := h m d k hk e he D
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hr] with s hs A _ _ _ _ q z K hc hq hz H ht hH
  obtain ⟨L,P,O,κ,ε,hε,hP,hO,ho⟩ := ht.reported
  exact hs hc hq hz ⟨ht.homogeneous,ht.push,L,P,O,κ,ε,hε.trans hd,hP,hO,ho⟩ hH

namespace Profile

variable (p : Profile v g w Z D hκ r f S χ)

theorem physical : Update.Ring.Physical p.ν p.δ := by
  obtain ⟨η,_,_,_,hη,_,_,_,hR,_⟩ := p.admits.strong.admits.1
  exact reduce hR hη

theorem shield : Screen p.ν p.δ :=
  screen p.state (p.admits.separation p.state)

theorem steps : ∀ᶠ s in g, ∀ i < 2*p.R s,
    Update.Ring.Step p.ν v.interior (p.q s i) (p.q s (i+1)) p.δ := by
  have hd := p.compare (Chain.Scale.Report.Gain.Carrier.Balance.Phase.schedule 0)
  exact Actual.Jet.steps p.geometry p.hh hd.backing.coarse le_rfl

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
