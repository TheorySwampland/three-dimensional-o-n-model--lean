module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Reindex

/-! On the exterior of the stopped region keep precisely the vacancy subsets compatible with that exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Acceleration Turn
open Draw (Marked Mark markedPackets mem_markedPackets Agrees output)
open Register (Geometry Packet)
open Stress.Fixed.Construction.Mesh.Root
open Lift (marker marked_only supplement)
open scoped Classical

variable {H r u δ : ℝ} {m : ℕ} {M A : Finset Site}
    {V D S : Finset (Finset Site)} {p q : Marked}

theorem Vacancy.output (hv : Vacancy m M p.2 V) :
    Draw.output m p.2 = Draw.output m (Draw.part p V).2 ∪ Register.output m (p.1 \ V) := by
  rw [(Draw.part_agrees hv.1).output_eq,Draw.part_fst hv.1]
  have he : Register.output m (p.1 \ V) = (p.1 \ V).biUnion (Draw.title m p.2) := by
    refine biUnion_congr rfl fun X hX => ?_
    obtain ⟨y,_,rfl⟩ := mem_image.mp (hv.2.1 hX)
    exact (singleton_title (mem_sdiff.mp hX).1 p.2).symm
  rw [he,← union_biUnion,union_sdiff_of_subset hv.1]
  rfl

theorem complete_output (ha : A ⊆ M \ output m p.2) :
    output m (complete m p A).2 = output m p.2 ∪ A := by
  have hd : Disjoint A (output m p.2) :=
    disjoint_left.mpr fun _ hy => (mem_sdiff.mp (ha hy)).2
  rw [(complete_vacant ha).output,complete_orig,recover_free hd]

theorem part_price (hv : Vacancy m M p.2 V) : Draw.price (Draw.part p V).1 = Draw.price p.1 := by
  have hd : Disjoint (Register.output m (p.1 \ V)) (output m (Draw.part p V).2) :=
    disjoint_left.mpr fun _ hy => (mem_sdiff.mp (hv.free hy)).2
  rw [← complete_price hd]
  have hh := complete_unique (Draw.part_agrees hv.1)
    (show Vacancy m M p.2 (Draw.part p V).1 by rw [Draw.part_fst hv.1]; exact hv)
  rw [Draw.part_fst hv.1] at hh
  rw [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
