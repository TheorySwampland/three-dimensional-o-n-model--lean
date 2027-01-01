module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Contact
import Mathlib.Tactic.Ring

/-! For a finite physical list of additions, the total number of visits
requiring an original private kernel is linear in that list. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open Frontier.Letter (Placement Register Mesh Cubes)
open Frontier.Letter.Physical (daughter indexDecidable stopDecidable mem_below)
open Shield.Lattice (Regular size size_pos size_later point point_eq position_mem pixel_near
  center_mem centerAt_eq loc axis_dist)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile mem_tile width)
open Recovery.Layer.Band.Tree (tile_combine child combine)
attribute [local instance 2000] indexDecidable stopDecidable siteChoice

variable {m j k ℓ N l r : ℕ} {L : Experiment.Layout m} {A : Finset L.Index}
    {x : L.Index} {z : Site} {E : Finset (ℕ × Site)}

variable (A : Finset L.Index) (E : Finset (ℕ × Site))


variable (ℓ N : ℕ) (hl : Regular L)
    (hd : (A : Set L.Index).Pairwise fun i j =>
      Disjoint (Frontier.Letter.Physical.below L i) (Frontier.Letter.Physical.below L j))
    (hn : ∀ x ∈ A, ∃ i, x = Sum.inr i)

local notation "π₀" => placement A E ℓ N hl hd hn
local notation "w₀" => size m ℓ N

open Frontier.Letter (Attached)
variable {b : ℝ} {D : ℕ} (W : ℕ → Finset Site) (hb : 2 ≤ b)
local notation "G₀" => fun i => grid (W i) (w₀ (i+1)) b (size_pos m ℓ N (i+1)) hb

def occupied (hm : 0 < m) (hr : 0 < r) (hc : ∀ j, needed A r j ⊆ W j) :
    Cubes π₀ (needed A r) (capacity b) :=
  cubes (w := fun i => w₀ (i+1)) hm hr hl (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => size_pos ..) (fun i => by rw [size_later m ℓ N (i+1) 1,pow_one]) hb hc
    (held A E ℓ N hl hd hn)

include hl hd hn in
theorem expense (hm : 0 < m) (hr : 0 < r) (hc : ∀ j, needed A r j ⊆ W j)
    {a : ℕ → ℕ} (ha : ∀ j, (arrivals E j).card ≤ D * a j)
    (hD : b+1 ≤ D)
    (h : ∀ j, Attached ((G₀) j).touch (((G₀) j).around ((register A E).current j))
      (arrivals E j)) (n : ℕ) :
    ∑ j ∈ range n, (previous A E j ∩ needed A r j).card ≤
      (capacity b * D^2 + D) * ∑ j ∈ range n, a j :=
  (occupied A E ℓ N hl hd hn W hb hm hr hc).count
    (fun j => (layer_count A E ℓ N hl hd hn j).trans (ha j))
    (fun j => attached A E ℓ N hl hd hn W hb hD j (h j)) n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
