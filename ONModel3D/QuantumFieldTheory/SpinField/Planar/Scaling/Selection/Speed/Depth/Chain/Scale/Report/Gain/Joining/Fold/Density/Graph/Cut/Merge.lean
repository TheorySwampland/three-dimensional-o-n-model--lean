module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Scheme

/-! A completed insertion in a forest belongs to one branch. All
other branches become part of the unchanged exterior context. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut WordJet Network Diagram TrivSqZeroExt
open Cut.Scheme (merge)
open scoped Classical

variable {α β : Type} {s : Shape} (u v : Slot α β → Direction)

theorem state_merge (D : Finset (Branch s)) (P : Branch s → Program α β) :
    state u v (merge D P) = ∏ i ∈ D, state u v (P i) :=
  Scheme.value_merge ..

theorem closed_merge (D : Finset (Branch s)) (P : Branch s → Program α β) (A : Program α β) :
    closed u v (merge D P) A = ∑ i ∈ D, closed u v (P i) (A.mul (merge (D.erase i) P)) := by
  rw [closed,state_merge,second_product,mul_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [closed,state_mul,fst_mul,state_merge,first_product,mul_comm (snd (state u v (P i))),
    mul_assoc]

theorem root_merge (D : Finset (Branch s)) (P : Branch s → Program α β) (A : Program α β)
    {i : Branch s} (hi : i ∈ D) :
    root u v (A.mul (merge D P)) = root u v ((A.mul (merge (D.erase i) P)).mul (P i)) := by
  simp only [root,state_mul,state_merge,mul_assoc,prod_erase_mul D _ hi]

theorem root_empty (P : Program α β) :
    root u v ((Program.word 0).mul P) = root u v P := by
  rw [root,root,state_mul,state_word,Multiset.map_zero,Multiset.prod_zero,fst_mul,
    fst_inl,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
