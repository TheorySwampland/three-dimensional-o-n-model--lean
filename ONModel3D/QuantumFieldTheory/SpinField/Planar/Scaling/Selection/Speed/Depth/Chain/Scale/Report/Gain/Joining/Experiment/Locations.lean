module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Spots
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Placed

/-! Rotating the chart labels preserves the complete menu of exterior readings, including its physical prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter MeasureTheory Reference NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 digit)
open Recovery.Smooth.Exterior
open Recovery.Smooth.Exterior.Ball (values)
open Translation (Tilt)
open Translation.Placement (ancestor Uses sensor tests Index Decoder At)
open Selection.Letter.Packet.Field (rebase)
open Spherical.Atlas (Resolution origin number)
open scoped Classical Topology

namespace Exchange

variable {A : Type} [Fintype A] [MeasurableSpace A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {S : LatticeFamily} {m L n k N i : ℕ} {Δ : ℝ}
    {T : Tilt (Word A m)} {J : Finset Index} {P : Decoder Index A} {Y : Reader (Word A m)}
    {s : Resolution} {d : Spacing} {c : Spacing}
    {β : Group3 →* Equiv.Perm A} {V : Reader A} {g : Group3}
    (v : Translation.Placement.Outer (normalizedLaw Q) Y n N T.zone)
    (u : Pixels.Placed m k L i (fun z hz hu => (v z hz hu).image) J)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : Uses P J)
local notation "p₀" => (Pixels.Placed.patch u hS hp (axialUnit hν) Δ)


structure Locations {Z : Finset Site} (s : Resolution) (d : Spacing) (Δ : ℝ) (I : Site → Fin (s.count n))
    (v : Translation.Placement.Outer (normalizedLaw Q) Y n N Z) : Prop where
  cap : ∀ z hz hu, At s n (I z) d origin Δ (v z hz hu)
  far : ∀ z ∈ Z, z ∉ box N → Translation.Placement.Beyond s n N (I z) d origin
  unique : Set.InjOn I (↑(Z \ box N) : Set Site)

variable {I : Site → Fin (s.count n)}

def PricedCells (T : Tilt (Word A m)) (τ : ℝ) (β : Group3 →* Equiv.Perm A)
    (N n : ℕ) (s : Resolution) (I : Site → Fin (s.count n)) (g : Group3) : Prop :=
  (∀ z : ↥(box N), ∀ x,
    (1 + T.u (digit g.1 N z).val (Carrier.Spin.carryWord β g m x) τ).re =
      (1 + T.u z.val x τ).re) ∧
  ∀ z : ↥(T.zone \ box N), ∃ w : ↥(T.zone \ box N),
    number (s.width n) (I w.val) = Spherical.Atlas.Cell.turn g.1 (number _ (I z.val)) ∧
    ∀ x, (1 + T.u w.val (Carrier.Spin.carryWord β g m x) τ).re = (1 + T.u z.val x τ).re

theorem Locations.placed (h : Locations s d Δ I v) (m' k L i : ℕ)
    (J : Finset Index) :
    Pixels.Placed m' k L i (fun z hz hu => (v z hz hu).image) J :=
  Translation.Placement.placed h.cap h.far h.unique m' k L i J

theorem Locations.action (h : Locations s d Δ I v) {τ : ℝ}
    (hc : PricedCells T τ β N n s I g) :
    ∃ e : Equiv.Perm ↥(T.zone \ box N), Paid T τ β g e ∧
      ∀ z, number (s.width n) (I (e z).val) =
        Spherical.Atlas.Cell.turn g.1 (number _ (I z.val)) := by
  let f := fun z : ↥(T.zone \ box N) => number (s.width n) (I z.val)
  have hi : Function.Injective f := fun z w he =>
    Subtype.ext (h.unique z.property w.property ((number _).injective he))
  obtain ⟨e,he⟩ := permute hi (Spherical.Atlas.Cell.turn g.1) fun z =>
    (hc.2 z).imp fun _ hh => hh.1
  refine ⟨e,?_,he⟩
  unfold Paid
  refine Exchange.cases (fun z => ?_) (fun z => ?_)
  · rw [move_inner]
    exact hc.1 z
  rw [move_outer]
  obtain ⟨w,hw,hy⟩ := hc.2 z
  rw [show e z = w from hi ((he z).trans hw.symm)]
  exact hy

end Exchange
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
