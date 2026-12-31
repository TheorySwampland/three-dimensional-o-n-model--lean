module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Transition

/-! Every microscopic activated subset is represented by exactly one packet of connected supports. -/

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

open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (pieces)

theorem piece_connected (hH : 0 ≤ H) {U : Finset Site} (h : Y ∈ pieces (lattice H) U) :
    Connected H Y := by
  have he := (mem_filter.mp h).2
  refine ⟨he.1,fun X Z hx hz h => (contact_iff hH).mp (he.2 X Z hx hz ?_)⟩
  rw [h]
  ext
  simp only [mem_union]

theorem opening {E : Type*} [AddCommMonoid E] (hH : 0 ≤ H) (U : Finset Site)
    (f : Finset Site → E) :
    (∑ D ∈ packets H (pieces (lattice H) U), f (support D)) =
      ∑ Y ∈ U.powerset, f Y := by
  refine sum_bij (fun D _ => support D) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro D hD
    refine mem_powerset.mpr fun x hx => ?_
    obtain ⟨Y,hY,hy⟩ := mem_support.mp hx
    exact mem_powerset.mp (mem_filter.mp ((mem_packets.mp hD).1 hY)).1 hy
  · intro D hD T hT
    exact (mem_packets.mp hD).2.unique (mem_packets.mp hT).2
  intro Y hY
  obtain ⟨D,hd,he⟩ := Vacuum.decompose (lattice H) Y
  have hh : support D = Y := by
    refine Eq.trans ?_ he
    ext
    simp [support,cover]
  refine ⟨D,mem_packets.mpr ⟨?_,?_,?_⟩,hh⟩
  · intro X hx
    exact mem_filter.mpr ⟨mem_powerset.mpr
      ((hd.piece hx).1.trans (mem_powerset.mp hY)),(hd.piece hx).2⟩
  · intro X hx
    exact piece_connected hH (U := Y) (((blocks _).mem_families.mp hd).1 hx)
  exact fun X hx Z hz hn => (apart_iff hH).mp (hd.apart hx hz hn)

theorem first_includes (m : ℕ) (H : ℝ) {U U' : Finset Site}
    (hu : U.image (Block.index 0 m) ⊆ U') :
    Includes m H (pieces (lattice H) U) (pieces (lattice H) U') := by
  intro D hd hc
  refine mem_filter.mpr ⟨mem_powerset.mpr fun y hy => ?_,connected hc.2⟩
  obtain ⟨x,hx,hxy⟩ := hc.1.root hy
  obtain ⟨X,hX,hx⟩ := mem_support.mp hx
  exact hu (mem_image.mpr ⟨x,mem_powerset.mp (mem_filter.mp (hd hX)).1 hx,
    Block.mem_tile.mp hxy⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
