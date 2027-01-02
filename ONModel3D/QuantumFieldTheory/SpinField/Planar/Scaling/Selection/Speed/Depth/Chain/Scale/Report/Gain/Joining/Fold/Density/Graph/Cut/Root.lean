module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Split

/-! At a root only the open word varies. The coefficients of all
completed words, with their own reference factors, remain intact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut WordJet PowerSeries TrivSqZeroExt
open scoped Classical

variable {α β : Type} (u v : Slot α β → Direction)

theorem root_eq (P : Program α β) :
    root u v P = ∑ i, C (P.weight i) * v (.inl (P.free i)) * ((P.done i).map u).prod := by
  have hf (w : Multiset (Slot α β)) :
      fst ((w.map (liftSlot u v)).prod) = (w.map u).prod := by
    induction w using Multiset.induction_on with
    | empty => rw [Multiset.map_zero,Multiset.prod_zero,fst_one,Multiset.map_zero,Multiset.prod_zero]
    | cons z w ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,fst_mul,ih,Multiset.map_cons,Multiset.prod_cons]
      rfl
  rw [root,state,Program.value,fst_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  have hp := state_word u v (P.free i)
  rw [state,Program.value_word] at hp
  have hm := map_multiset_prod (embed α) ((P.done i).map (liftSlot u v))
  rw [Multiset.map_map] at hm
  rw [hp,← hm,mul_right_comm,RingHom.comp_apply,← map_mul,fst_mul,first_embed,fst_inl,
    ← Algebra.smul_def,map_smul,smul_eq_mul,read_word,fst_mul,hf]
  exact mul_right_comm _ _ _

theorem root_plain {P : Program α β} (h : P.plain) :
    root u v P = P.mean C (fun w => v (.inl w)) := by
  simp only [root_eq,Program.mean,h _,Multiset.map_zero,Multiset.prod_zero,mul_one]

theorem root_word (w : Multiset α) : root u v (Program.word w) = v (.inl w) := by
  rw [root,state_word,fst_inl,read_word]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
