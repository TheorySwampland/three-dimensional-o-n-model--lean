module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Request
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Site

/-! Separate each currently stopped position into an already active position and a genuinely unchanged ordinary letter. Keep the latter outside the norm estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join

open Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open Recovery.Layer.Band.Tree (child offset)
open Translation.Placement (ancestor)
open Precision.Circuit.Roster (coreSites)
open Letter.Period.Magnetic.Packing (Grid)
open scoped Classical
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {m i j N : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index} {x y : Site} {U V : Finset Site} {J : Finset (Grid m)}
    (hr : ∀ j y, L.Regular j y)
    (ha : (A : Set L.Index).Pairwise fun i j => Disjoint (below L i) (below L j))

set_option maxHeartbeats 800000

open Precision.Circuit.Roster (Core coreSites)
variable {H : ℝ} {D : Finset Site}
local notation "W₀" => (width m : ℝ)

open Acceleration.Register (Packet size)
open Turn.Draw (Marked)
variable {p : Marked} {Y I : Finset Site} {v : Finset (Finset Site)}
  {r u δ : ℝ}

open Precision.Circuit.Board (vacant)
open Precision.Circuit.Regroup (options)
open Precision.Circuit.Transmit (target)
open Precision.Circuit.Prune (place)
open Precision.Circuit.Roster (Words)
variable {M X : Finset Site} (w : ↥(options m (X \ M) p))

abbrev held (A : Finset L.Index) (j : ℕ) (V : Finset Site) := V ∪ sites A j

abbrev requested (J : Finset (Grid m)) (A : Finset L.Index) (j : ℕ) (V : Finset Site) :=
  V ∩ required J A j

def ordinary (J : Finset (Grid m)) (I U : Finset Site) (w : Finset (Finset Site)) :=
  coreSites J I \ (U ∪ Acceleration.Register.support w)

theorem partition (Y U : Finset Site) (v : Finset (Finset Site)) :
    changed Y U v ∪ free Y U v = Y := by
  ext
  simp only [changed,free,mem_inter,mem_union,mem_sdiff]
  grind

theorem changed_free : Disjoint (changed Y U v) (free Y U v) :=
  disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (mem_inter.mp hx).2

theorem split_vacant (A : Finset L.Index) (j : ℕ) (U I : Finset Site)
    (J : Finset (Grid m)) :
    vacant (place J (U ∪ sites A j) I p w) U w.val =
      ordinary J I U w.val ∪ free (sites A j) U w.val := by
  ext
  simp only [vacant,place,ordinary,free,mem_union,mem_sdiff]
  grind

include hr ha in
theorem separated (hI : I ⊆ required J A (j+1)) :
    Disjoint (ordinary J I U v) (free (sites A j) U v) :=
  Disjoint.mono sdiff_subset sdiff_subset (stops_separate hr ha hI).symm

theorem ordinary_card :
    (ordinary J I U v).card ≤ I.card * J.card :=
  (card_le_card sdiff_subset).trans core_card

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join
end
