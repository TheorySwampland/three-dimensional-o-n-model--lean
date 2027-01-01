module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Update

/-! Equality of the active lists needs agreement only inside the finite region visible from the marked cells. -/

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

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (hits edges)
open Shield.Frontier.Letter (Attached)
variable {j k p : ℕ} {V : Finset (Finset Site)} {X : Finset Site}

open Vacuum (pieces)
variable {S' D' : Finset (Finset Site)} {U U' : Finset Site} {B : ℝ}

theorem active_subset (hH : 0 ≤ H) (hd : D' ⊆ S')
    (h : ∀ X ⊆ fringe m H k M, X ∈ D → X ∈ D') :
    active m H S D M k ⊆ active m H S' D' M k := by
  intro V hV
  obtain ⟨ha,hp,hs⟩ := mem_active.mp hV
  obtain ⟨hv,hc⟩ := mem_packets.mp hp
  have hu : V ⊆ D' := fun X hx =>
    h X ((subset_support hx).trans (support_subset hH hV)) (hv hx)
  have hb := hu.trans hd
  refine mem_active.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hb,?_⟩,mem_packets.mpr ⟨hu,hc⟩,hs⟩
  exact Attach.transport (mem_filter.mp ha).2
    (fun X hx he => mem_filter.mpr ⟨hb hx,(mem_filter.mp he).2⟩)
    (fun _ _ Y hy he => mem_filter.mpr ⟨hb hy,(mem_filter.mp he).2⟩)

def outside (H : ℝ) (U Z : Finset Site) := distant (lattice H) (pieces (lattice H) U) Z

theorem outside_subset (H : ℝ) (U Z : Finset Site) : outside H U Z ⊆ pieces (lattice H) U :=
  filter_subset _ _

theorem common_side (hH : 0 ≤ H) (h : fringe m H k M ⊆ U') (Z : Finset Site) :
    active m H (pieces (lattice H) U) (outside H U Z) M k ⊆
      active m H (pieces (lattice H) U') (outside H U' Z) M k := by
  refine active_subset hH (outside_subset ..) ?_
  intro X hx ht
  obtain ⟨hp,ha⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (hx.trans h),(mem_filter.mp hp).2⟩,ha⟩

theorem common (hH : 0 ≤ H) (h : fringe m H k M ⊆ U) (h' : fringe m H k M ⊆ U')
    (Z : Finset Site) :
    active m H (pieces (lattice H) U) (outside H U Z) M k =
      active m H (pieces (lattice H) U') (outside H U' Z) M k :=
  Subset.antisymm (common_side hH h' Z) (common_side hH h Z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
