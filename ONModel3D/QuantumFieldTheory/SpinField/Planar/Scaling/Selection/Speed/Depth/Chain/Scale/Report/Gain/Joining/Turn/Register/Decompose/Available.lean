module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Exterior
import Mathlib.Tactic.Linarith

/-! Exclude a forbidden coarse region for each realized marking, then check fine separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset Reference
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration.Register (Packet support size span region Geometry lattice mem_support subset_support)
open Translation.Vacuum (blocks touch distant)
open scoped Classical

variable {X Y Z M : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E S T P V W : Finset (Finset Site)} {p q a b : Marked} {C C' : Finset Marked}


open Translation.Packet (packets mem_packets)
open Acceleration.Register (contact_iff singleton_connected)

def Available (m : ℕ) (H : ℝ) (S D : Finset (Finset Site)) (M : Finset Site) : Prop :=
  ∀ p : Marked, p.1 ⊆ S → Packet H p.1 → (lattice H).Apart (output m p.2) M → p.1 ⊆ D

theorem covers (g : Geometry m H r u δ)
    {M' : Finset Site} (hm : M.image (Block.index 0 m) ⊆ M') :
    Available m H S (distant (lattice H) S M) M' := by
  intro p hs hp ha X hX
  refine mem_filter.mpr ⟨hs hX,?_⟩
  by_contra hn
  obtain ⟨x,hi,y,hj,h⟩ := (contact_iff g.positive.le).mp hn
  let a : Mark {{y}} := fun Y => ⟨y,by rw [mem_singleton.mp Y.property]; exact mem_singleton_self _⟩
  have hy : title m a {y} ⊆ M' := by
    rw [title_singleton m a (mem_singleton_self _),singleton_subset_iff]
    exact hm (mem_image_of_mem _ hj)
  refine first_contact (a := p.2) (b := a) g hX (mem_singleton_self _) (hp.connected X hX)
    (singleton_connected g.positive.le y) hi (mem_singleton_self y) ?_
    (ha.restrict (subset_output m p.2 hX) hy)
  linarith only [h,mul_le_mul_of_nonneg_left g.broad g.positive.le]

theorem packet_union (g : Geometry m H r u δ)
    (hp : Packet H p.1) (hq : Packet H q.1)
    (ha : (lattice H).Apart (output m p.2) (output m q.2)) : Packet H (p.1 ∪ q.1) := by
  constructor
  · exact fun X hX => (mem_union.mp hX).elim (hp.connected X) (hq.connected X)
  intro X hX Y hY hn x hx y hy
  rcases mem_union.mp hX with hx'|hx' <;> rcases mem_union.mp hY with hy'|hy'
  · exact hp.apart X hx' Y hy' hn x hx y hy
  · exact distinct g hp hq ha hx' hy' hx hy
  · exact distinct g hq hp ha.flip hx' hy' hx hy
  exact hq.apart X hx' Y hy' hn x hx y hy

theorem isolation (g : Geometry m H r u δ)
    (hp : Packet H p.1) (hq : Packet H q.1)
    (ha : (lattice H).Apart (output m p.2) (output m q.2)) (hX : X ∈ q.1) :
    Acceleration.Register.Isolated m H (p.1 ∪ q.1) X ↔ Acceleration.Register.Isolated m H q.1 X := by
  refine and_congr_right' ⟨fun h Y hY => h Y (mem_union_right _ hY),?_⟩
  intro h Y hY hn x hx y hy
  rcases mem_union.mp hY with hY|hY
  · exact apart g hq hp ha.flip hX hY hx hy
  exact h _ hY hn _ hx _ hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
