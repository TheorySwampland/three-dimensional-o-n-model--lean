module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup.Fuse

/-! Test a vacancy one discarded input at a time and restrict it to any packet with the same marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup

open Finset Acceleration Turn
open Register (Geometry Packet lattice contact_iff)
open Draw (Marked Mark output Choice markedPackets mem_markedPackets Agrees Includes Available
  attached splits mem_splits fuse exteriorSet combined ensemble outside)
open Translation.Packet (packets packets_eq mem_packets)
open Translation.Vacuum (blocks distant)
open Stress.Fixed.Construction.Mesh.Root
open Precision.Count (Connected)
open Lift (marker)
open scoped Classical

variable {H r u δ : ℝ} {m : ℕ} {M A U B X Y : Finset Site}
    {S D P T V W : Finset (Finset Site)} {p q : Marked}

theorem vacancy_iff :
    Vacancy m A p.2 V ↔ V ⊆ p.1 ∧ ∀ X ∈ p.1, X ∉ V →
      X ∈ A.image (marker m) ∧ ∀ Z ∈ V,
        Disjoint (Draw.title m p.2 X) (Draw.title m p.2 Z) := by
  constructor
  · rintro ⟨hv,ha,hd⟩
    refine ⟨hv,fun X hX hx => ?_⟩
    have hh := mem_sdiff.mpr (And.intro hX hx)
    refine ⟨ha hh,fun Z hZ => disjoint_left.mpr ?_⟩
    intro y hy hz
    refine disjoint_left.mp hd (Register.mem_output.mpr ⟨X,hh,?_⟩)
      (mem_biUnion.mpr ⟨Z,hZ,hz⟩)
    obtain ⟨x,_,rfl⟩ := mem_image.mp (ha hh)
    rwa [singleton_title hX p.2] at hy
  rintro ⟨hv,ha⟩
  refine ⟨hv,fun X hX => (ha X (mem_sdiff.mp hX).1 (mem_sdiff.mp hX).2).1,
    disjoint_left.mpr ?_⟩
  intro y hy hz
  obtain ⟨X,hX,hy⟩ := Register.mem_output.mp hy
  obtain ⟨Z,hZ,hz⟩ := mem_biUnion.mp hz
  obtain ⟨hX,hx⟩ := mem_sdiff.mp hX
  obtain ⟨hm,hd⟩ := ha X hX hx
  obtain ⟨x,_,rfl⟩ := mem_image.mp hm
  refine disjoint_left.mp (hd Z hZ) ?_ hz
  rwa [singleton_title hX p.2]

theorem restrict (hv : Vacancy m A p.2 V) (h : Agrees q p) :
    Vacancy m A q.2 (V ∩ q.1) := by
  obtain ⟨_,ha⟩ := vacancy_iff.mp hv
  refine vacancy_iff.mpr ⟨inter_subset_right,fun X hX hx => ?_⟩
  obtain ⟨hs,hd⟩ := ha X (h.1 hX) (fun ht => hx (mem_inter.mpr ⟨ht,hX⟩))
  refine ⟨hs,fun Z hZ => ?_⟩
  rw [h.title_eq hX,h.title_eq (mem_inter.mp hZ).2]
  exact hd Z (mem_inter.mp hZ).1

def options (m : ℕ) (A : Finset Site) (p : Marked) : Finset (Finset (Finset Site)) :=
  p.1.powerset.filter (Vacancy m A p.2)

theorem mem_options : V ∈ options m A p ↔ Vacancy m A p.2 V := by
  rw [options,mem_filter,mem_powerset]
  exact ⟨And.right,fun hv => ⟨hv.1,hv⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup
end
