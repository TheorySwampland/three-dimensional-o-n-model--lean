module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Pixel
import Mathlib.Tactic.Linarith

/-! Inside the physical volume every raw site has one ancestor at
each requested level. Full blocks can therefore be used without
any periodic boundary convention. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {m n ℓ N R : ℕ} {L : Layout m}
    {i j : L.Index} {a b : ℕ}

open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (tile index index_mem mem_tile center)
open Frontier.Letter.Physical (daughter Descends mem_below)
open Layer (Below)
variable {x y z : Site} {r : ℝ} {o : Space}
    {d : ℕ} {t : ↥L.nodes}

theorem descend_to (h : Regular L) (hx : x ∈ L.pixels ℓ i) (ha : a ≤ L.level i) :
    ∃ j, L.level j = a ∧ Below L i j ∧ x ∈ L.pixels ℓ j := by
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le ha
  clear ha
  induction b generalizing i with
  | zero => exact ⟨i,hb,.self _ _,hx⟩
  | succ b ih =>
    rcases i with p|z
    · change 0 = a + (b+1) at hb
      omega
    rw [L.partition ℓ z (h _ _)] at hx
    obtain ⟨d,_,hd⟩ := mem_biUnion.mp hx
    change z.val.1+1 = a + (b+1) at hb
    obtain ⟨j,hj,hu,hx⟩ := ih hd (by rw [L.daughter_level]; omega)
    exact ⟨j,hj,(Below.daughter _ _).trans hu,hx⟩

theorem below_of_pixel (h : Regular L) (hi : x ∈ L.pixels ℓ i) (hj : x ∈ L.pixels ℓ j)
    (ha : L.level j ≤ L.level i) : Below L i j := by
  obtain ⟨k,hk,hu,hx⟩ := descend_to h hi ha
  exact unique_pixel hk hx hj ▸ hu

structure Territory (L : Layout m) (ℓ N : ℕ) (o : Space) (r : ℝ) : Prop where
  regular : Regular L
  covers : ∀ x, dist o (loc m ℓ N x) ≤ r → ∃ i, L.level i = N ∧ x ∈ L.pixels ℓ i

namespace Territory

variable (h : Territory L ℓ N o r)

include h

theorem cover (ha : a ≤ N) (hx : dist o (loc m ℓ N x) ≤ r) :
    ∃ i, L.level i = a ∧ x ∈ L.pixels ℓ i := by
  obtain ⟨j,hj,hu⟩ := h.covers x hx
  obtain ⟨i,hi,_,hx⟩ := descend_to h.regular hu (ha.trans hj.ge)
  exact ⟨i,hi,hx⟩

theorem above (ha : a ≤ N) (hj : L.level j ≤ a) (hx : dist o (point L ℓ N j) ≤ r) :
    ∃ i, L.level i = a ∧ Below L i j := by
  obtain ⟨i,hi,hu⟩ := h.cover (x := L.position ℓ j) ha (by rw [loc,point_eq]; exact hx)
  exact ⟨i,hi,below_of_pixel h.regular hu (position_mem ..) (hj.trans hi.ge)⟩

theorem slot (ha : a ≤ N) (hx : dist o (centerAt m ℓ N a x) ≤ r) :
    ∃ i, L.level i = a ∧ L.slot i = x := by
  obtain ⟨i,hi,hu⟩ := h.cover (x := Block.center 0 (Layout.radius m ℓ a) x) ha
    (by rw [centerAt_eq]; exact hx)
  rw [Layout.pixels,hi] at hu
  exact ⟨i,hi,(mem_tile.mp hu).symm.trans (mem_tile.mp (center_mem ..))⟩

end Territory

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
