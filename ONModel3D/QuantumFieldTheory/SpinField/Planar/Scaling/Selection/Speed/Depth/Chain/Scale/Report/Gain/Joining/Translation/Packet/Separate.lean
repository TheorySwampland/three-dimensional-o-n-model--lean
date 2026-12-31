module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Exterior

/-! A valid selected packet and a valid exterior packet have valid union. No selected site is used to decide isolation of an exterior singleton. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Joining.Precision.Partition (free)
open Vacuum (free_iff edges hits)
open Precision.Count (Connected)

def exteriorSet (m : ℕ) (H : ℝ) (S : Finset (Finset Site)) (M : Finset Site)
    (V : Finset (Finset Site)) :=
  free (edges (lattice H) (title m) S) (hits (lattice H) (title m) S M) S V

theorem exterior_set (hs : ∀ X ∈ S, Connected H X) (m : ℕ) (M : Finset Site)
    (V : Finset (Finset Site)) :
    exteriorSet m H S M V = available (lattice H) (title m) S (M ∪ output m V) := by
  ext X
  rw [exteriorSet,free_iff (fun X hX => title_nonempty m (hs X hX).1),available,mem_filter]
  constructor
  · rintro ⟨hx,ha⟩
    exact ⟨hx,ha.restrict Subset.rfl (by intro y hy; simpa only [mem_union,output,mem_biUnion] using hy)⟩
  rintro ⟨hx,ha⟩
  exact ⟨hx,ha.restrict Subset.rfl (by intro y hy; simpa only [mem_union,output,mem_biUnion] using hy)⟩

variable {V W : Finset (Finset Site)}

theorem apart_output (hv : W ⊆ available (lattice H) (title m) S (M ∪ output m V)) :
    (lattice H).Apart (output m V) (output m W) :=
  ((available_iff.mp hv).2.restrict Subset.rfl subset_union_right).flip

theorem packet_union (g : Geometry m H r u δ)
    (hv : Acceleration.Register.Packet H V) (hw : Acceleration.Register.Packet H W)
    (ha : (lattice H).Apart (output m V) (output m W)) :
    Acceleration.Register.Packet H (V ∪ W) := by
  constructor
  · exact fun X hX => (mem_union.mp hX).elim (hv.connected X) (hw.connected X)
  intro X hX Y hY hn x hx y hy
  rcases mem_union.mp hX with hx'|hx' <;> rcases mem_union.mp hY with hy'|hy'
  · exact hv.apart X hx' Y hy' hn x hx y hy
  · exact distinct g hv hw ha hx' hy' hx hy
  · exact distinct g hw hv ha.flip hx' hy' hx hy
  exact hw.apart X hx' Y hy' hn x hx y hy

theorem isolation (g : Geometry m H r u δ)
    (hv : Acceleration.Register.Packet H V) (hw : Acceleration.Register.Packet H W)
    (ha : (lattice H).Apart (output m V) (output m W)) {X : Finset Site} (hX : X ∈ W) :
    Isolated m H (V ∪ W) X ↔ Isolated m H W X := by
  refine and_congr_right' ⟨fun h Y hY => h Y (mem_union_right _ hY),?_⟩
  intro h Y hY hn x hx y hy
  rcases mem_union.mp hY with hY|hY
  · exact apart g hw hv ha.flip hX hY hx hy
  exact h _ hY hn x hx y hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
