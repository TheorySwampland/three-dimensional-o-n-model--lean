module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Complete

/-! Recover both the free parents and the complete fine-site assignment after the vacancy split. -/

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

theorem recover_free (h : Disjoint A (output m p.2)) :
    Register.output m ((complete m p A).1 \ p.1) = A := by
  rw [complete_fst,supplement,union_sdiff_cancel_left (insert_apart h).symm,Lift.marker_output]

theorem complete_vacant (ha : A ⊆ M \ output m p.2) :
    Vacancy m M (complete m p A).2 p.1 := by
  have hd : Disjoint A (output m p.2) :=
    disjoint_left.mpr fun _ hy => (mem_sdiff.mp (ha hy)).2
  refine ⟨(complete_agrees m p A).1,?_,?_⟩
  · rw [complete_fst,supplement,union_sdiff_cancel_left (insert_apart hd).symm]
    exact image_mono _ (ha.trans sdiff_subset)
  rw [recover_free hd,← (complete_agrees m p A).output_eq]
  exact hd

theorem complete_unique (hp : Agrees p q) (hv : Vacancy m M q.2 p.1) :
    complete m p (Register.output m (q.1 \ p.1)) = q := by
  let A := Register.output m (q.1 \ p.1)
  have hh : (complete m p A).1 = q.1 := by
    rw [complete_fst,supplement,(marked_only hv.2.1).2,union_sdiff_of_subset hp.1]
  refine Agrees.eq_of_fst (a := q) ⟨hh.subset,?_⟩ ⟨Subset.rfl,fun _ _ => rfl⟩ hh
  intro X hX
  have hq : X ∈ q.1 := hh.subset hX
  by_cases hxp : X ∈ p.1
  · exact ((complete_agrees m p A).2 X hxp).symm.trans (hp.2 X hxp)
  obtain ⟨y,_,rfl⟩ := mem_image.mp (hv.2.1 (mem_sdiff.mpr ⟨hq,hxp⟩))
  exact (mem_singleton.mp (Draw.pick_mem _ hX)).trans (mem_singleton.mp (Draw.pick_mem _ hq)).symm

theorem Vacancy.free (hv : Vacancy m M q.2 V) :
    Register.output m (q.1 \ V) ⊆ M \ output m (Draw.part q V).2 := by
  rw [(Draw.part_agrees hv.1).output_eq,Draw.part_fst hv.1]
  exact fun _ hy => mem_sdiff.mpr
    ⟨(marked_only hv.2.1).1 hy,disjoint_left.mp hv.2.2 hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
