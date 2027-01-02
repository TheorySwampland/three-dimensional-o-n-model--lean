module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Matching
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Order

/-! Reserve the protection of an unmarked physical leg first. Among marked
regions choose the one with the smallest radius. The priority and cell
number are functions of the item and its native pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical
open Spherical.Atlas (chart_continuous chart_norm)
open UniqueCFT.Rigidity.Profile (Vector)
open MeasureTheory Filter
open scoped Topology Classical

open Network Network.Flow
open Spherical.Mixed (Graph)
open Spherical.Pressure.Convolution (entry inventory reorder_of_inventory)

variable {I : Type} [LinearOrder I] {s : I → Set Atlas.Space}
    {v w : Graph} {x : Atlas.Space} {i : I}
    {d : Item × Atlas.Space → Set Atlas.Space} {r : Item × Atlas.Space → ℝ}
    {c : Item × Atlas.Space → I}

def priority (r : Item × Atlas.Space → ℝ) (a : Item × Atlas.Space) :=
  if a.1.marks = 0 then (0:ℝ) else 1 + |r a|

def booking (s : I → Set Atlas.Space) (d : Item × Atlas.Space → Set Atlas.Space)
    (r : Item × Atlas.Space → ℝ) (c : Item × Atlas.Space → I) (v : Graph) :=
  reserve s (d ∘ entry v) (priority r ∘ entry v) (c ∘ entry v)

theorem booking_division (hs : Division s) (hd : ∀ a, MeasurableSet (d a))
    (r : Item × Atlas.Space → ℝ) (c : Item × Atlas.Space → I) (v : Graph) :
    Division (booking s d r c v) :=
  hs.reserve (fun a => hd (entry v a)) _ _

theorem booking_inventory (h : inventory v = inventory w) :
    booking s d r c v = booking s d r c w := by
  obtain ⟨e,he⟩ := reorder_of_inventory h
  exact reserve_reindex _ e (fun a => congrArg d (he a))
    (fun a => congrArg (priority r) (he a)) (fun a => congrArg c (he a))

theorem booking_fallback (h : ∀ a, x ∉ d (entry v a)) :
    x ∈ booking s d r c v i ↔ x ∈ s i :=
  reserve_fallback (d := d ∘ entry v) h

theorem booking_witness (h : x ∈ booking s d r c v i)
    (he : ∃ a, x ∈ d (entry v a)) :
    ∃ a, c (entry v a) = i ∧ x ∈ d (entry v a) ∧
      ∀ b, x ∈ d (entry v b) →
        priority r (entry v a) ≤ priority r (entry v b) ∧
        (priority r (entry v a) = priority r (entry v b) → i ≤ c (entry v b)) := by
  obtain ⟨a,ha,hx⟩ := reserve_witness (s := s) (d := d ∘ entry v)
    (r := priority r ∘ entry v) (c := c ∘ entry v) h he
  refine ⟨a,ha,hx.1,?_⟩
  intro b hb
  exact ⟨(hx.2 b hb).1,fun h' => ha.ge.trans ((hx.2 b hb).2 h')⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
