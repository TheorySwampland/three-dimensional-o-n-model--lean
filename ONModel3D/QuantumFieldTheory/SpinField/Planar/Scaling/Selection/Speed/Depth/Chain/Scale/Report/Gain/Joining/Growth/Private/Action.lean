module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Group

/-! The microscopic spin turn and the finite coordinate change have the
same law on initial observations. Later rows are integrated out first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Finset Filter Reference Carrier
open Joining.Shield.Frontier (Ordered)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent combine group)
open Carrier.Balance (batch weave tape tape_mean)
open scoped Classical Topology

variable {B : Type} [Fintype B] {m i k N : ℕ}

open Meet.Taylor (table)
open Carrier.Balance (Image attach_mean)
open Joining.Projection (historyLaw costAt)
open Recovery.Layer.Band.Tree (child)
open History (Stage)

namespace Private

variable {D U : Type} [Fintype U] {r n R R' j L₀ : ℕ} {d E : ℝ}
    {e : Experiment B m}

open MeasureTheory StatisticalMechanics NonGaussian
open Joining.Shield.Frontier (Sample Display)
open LayerBridge.Exterior (read)

open Recovery.Letter.Restart.Symmetry (Group3 site)
open Carrier.Spin (turn turn_law carryWord)

namespace Volume

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {β : Group3 →* Equiv.Perm B}
    {ι : Type} {l : Filter ι} {a : ι → Volume ν B U m}

def Acts (β : Group3 →* Equiv.Perm B) (a : Volume ν B U m)
    (g : Group3) (S : Finset Site) : Prop :=
  ∃ (u : Equiv.Perm a.State) (v : Equiv.Perm a.index),
    (∀ σ, Permutes a.book a.start (read a.region σ) (read a.region (turn g⁻¹ σ)) u v) ∧
    (∀ σ x, a.tilt.factor (read a.region σ,x) =
      a.tilt.factor (read a.region (turn g⁻¹ σ),u x)) ∧
    ∀ w z, z ∈ S → a.input w (site g.1 z) = carryWord β g m (a.input (u w) z)

theorem equivariant (J : Word B m → Law U)
    (h : ∀ g S, ∀ᶠ j in l, Acts β (a j) g S) :
    Equivariant β l (E₀ := fun j => (a j).experiment) (fun j => (a j).frame J) := by
  intro g S
  filter_upwards [h g S] with j hj
  obtain ⟨u,v,hs,hr,he⟩ := hj
  let t := (a j).tilt
  exact ⟨u,rotate_tilt (a j).sample t.measurable t.upper
    (fun x => ⟨t.positive x,(t.bounds x).2⟩) (a j).known (a j).display
    (turn_law (a j).free g⁻¹) hs hr,he⟩

end Volume

end Private

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
