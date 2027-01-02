module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Board.Fill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Register
import Mathlib.Tactic.Ring

/-! Place all original observations before charging any branch. Repeatedly adjoining the current stop set costs nothing because every such marker is already present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch

open Finset
open Shield.Lattice (size size_pos size_later size_self axis axis_dist axis_mul point)
open Stress.Fixed.Construction.Mesh.Root.Block (width index center)
open Acceleration.Register (Geometry width_real)
open scoped Classical
set_option maxHeartbeats 900000

namespace Window

variable {m j : ℕ} {r H u δ d : ℝ} {L : Experiment.Layout m} {A : Finset L.Index}
    {X Y V : Finset Site} {x y : Site}
    (w : Window m)
local notation "W" => (width m:ℝ)
open Seed.Cap.Occupied.History (Cloud)
open Seed.Cap.Occupied.History.Cloud (Growth tax grow)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join (Linked)
variable {a b c : Cloud} {A₀ K : ℝ}

open Shield.Frontier.Letter.Physical.Ancestor (names)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop (sites sites_iff)
open Shield.Frontier.Letter.Physical (indexDecidable stopDecidable)
attribute [local instance 2000] indexDecidable stopDecidable

def initial (A : Finset L.Index) : Cloud where
  I := ↥A
  finite := inferInstance
  point i := placed w.pole w.origin w.dilation (Shield.Lattice.point L w.grid (w.last+1) i.val)
  height i := w.dilation * size m w.grid (w.last+1) (L.level i.val) / 16
  pos i := div_pos (mul_pos w.positive (size_pos ..)) (by norm_num)

theorem initial_stops (A : Finset L.Index) (j : ℕ) :
    w.Marks (w.initial A) j (Shield.Frontier.Letter.Physical.TreeLaw.Stop.sites A j) := by
  intro x hx
  obtain ⟨v,hv,he⟩ := (sites_iff _).mp hx
  rcases v with ⟨⟨i,y⟩,h⟩
  obtain rfl : i = j := congrArg Prod.fst he
  obtain rfl : y = x := congrArg Prod.snd he
  exact ⟨⟨Sum.inr ⟨_,h⟩,hv⟩,rfl,le_rfl⟩

theorem origin_cost (hm : 0 < m) {h : ℕ} (hK : 1 ≤ K) (hw : (1/16)*W ≤ K)
    (ht : ∀ x ∈ A, L.level x ≤ h)
    (hd : d ≤ K*(w.dilation*size m w.grid (w.last+1) h)) :
    (w.initial A).cost d ≤ (names L w.grid h A).card * fee (1/16) K := by
  refine names_bound hm w.positive (by norm_num) hK hw ht hd ?_ w.pole w.origin
  intro x
  change (1/16)*(w.dilation*size m w.grid (w.last+1) (L.level x.val)) ≤
    w.dilation*size m w.grid (w.last+1) (L.level x.val)/16
  exact le_of_eq (by ring)

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch
end
