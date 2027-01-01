module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup.Group

/-! A missing parent belongs to exactly one component and can never be protected. -/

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

def discarded (m : ℕ) (p : Marked) (V : Finset (Finset Site)) :=
  Register.output m (p.1 \ V)

theorem unprotected (hv : Vacancy m (A \ M) p.2 V) :
    Disjoint (discarded m p V) M := by
  refine disjoint_left.mpr fun _ hy => ?_
  exact (mem_sdiff.mp (mem_sdiff.mp (hv.free hy)).1).2

namespace Group

variable {I : Type} [Fintype I] {b : I → Marked} (hg : Group m p b)
include hg

theorem discarded_iff (v : Parts m A b) (y : Site) :
    y ∈ discarded m p (collect v) ↔ ∃ i, y ∈ discarded m (b i) (v i).val := by
  constructor
  · intro hy
    obtain ⟨X,hx,hy⟩ := Register.mem_output.mp hy
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨i,hi⟩ := hg.cover X hx
    exact ⟨i,Register.mem_output.mpr ⟨X,mem_sdiff.mpr
      ⟨hi,fun h => hn (mem_collect.mpr ⟨i,h⟩)⟩,hy⟩⟩
  rintro ⟨i,hy⟩
  obtain ⟨X,hx,hy⟩ := Register.mem_output.mp hy
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  refine Register.mem_output.mpr ⟨X,mem_sdiff.mpr ⟨(hg.agrees i).1 hx,fun h => hn ?_⟩,hy⟩
  rw [← hg.select v i]
  exact mem_inter.mpr ⟨h,hx⟩

theorem discarded_at (v : Parts m A b) (i : I) {y : Site} (hy : y ∈ output m (b i).2) :
    y ∈ discarded m p (collect v) ↔ y ∈ discarded m (b i) (v i).val := by
  rw [hg.discarded_iff]
  constructor
  · rintro ⟨j,hj⟩
    by_cases h : i = j
    · rwa [h]
    exact (disjoint_left.mp (hg.separate i j h) hy ((valid v j).inside hj)).elim
  exact fun h => ⟨i,h⟩

theorem discarded_near (v : Parts m (A \ M) b) (i : I) {y : Site}
    (hy : y ∈ M ∪ output m (b i).2) :
    y ∈ discarded m p (collect v) ↔ y ∈ discarded m (b i) (v i).val := by
  rcases mem_union.mp hy with h|h
  · exact ⟨fun hh => (disjoint_left.mp (unprotected (hg.combine v)) hh h).elim,
      fun hh => (disjoint_left.mp (unprotected (valid v i)) hh h).elim⟩
  exact hg.discarded_at v i h

end Group

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup
end
