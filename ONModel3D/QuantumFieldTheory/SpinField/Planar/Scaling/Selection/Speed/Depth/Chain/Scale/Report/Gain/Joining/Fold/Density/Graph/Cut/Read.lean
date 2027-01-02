module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.State

/-! Apply the word functional once to the open state. Varying that
functional differentiates the open piece. Varying its argument
differentiates a piece which has already been closed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut WordJet PowerSeries TrivSqZeroExt
open scoped Classical

variable {α β : Type} (u v : Slot α β → Direction)

theorem first_embed (α : Type) (z : DualNumber Direction) :
    fst (embed α z) = algebraMap Direction _ (fst z) := rfl

theorem second_embed (α : Type) (z : DualNumber Direction) :
    snd (embed α z) = algebraMap Direction _ (snd z) := rfl

def evaluate : DualNumber (Space α) →+ DualNumber Direction where
  toFun z := (read u (fst z), read v (fst z) + read u (snd z))
  map_zero' := by
    apply TrivSqZeroExt.ext <;> simp only [fst_mk,snd_mk,fst_zero,snd_zero,map_zero,add_zero]
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · change read u (fst (x+y)) = read u (fst x) + read u (fst y)
      rw [fst_add,map_add]
    change read v (fst (x+y)) + read u (snd (x+y)) =
      (read v (fst x) + read u (snd x)) + (read v (fst y) + read u (snd y))
    rw [fst_add,snd_add,map_add,map_add,add_add_add_comm]

theorem evaluate_word (z : DualNumber Direction) (w : Multiset α) :
    evaluate u v (embed α z * inl ((w.map (Free.token Direction)).prod)) =
      z * liftSlot u v (.inl w) := by
  apply TrivSqZeroExt.ext
  · change read u (fst _) = _
    rw [fst_mul,fst_mul,first_embed,fst_inl,← Algebra.smul_def,map_smul,smul_eq_mul,read_word]
    rfl
  change read v (fst _) + read u (snd _) = _
  simp only [fst_mul,DualNumber.snd_mul,first_embed,second_embed,fst_inl,snd_inl,
    mul_zero,zero_add,← Algebra.smul_def,map_smul,smul_eq_mul,read_word,liftSlot]
  rfl

theorem evaluate_state (P : Program α β) :
    evaluate u v (state u v P) = P.finish constants (liftSlot u v) := by
  rw [state,Program.value,map_sum,Program.finish]
  refine sum_congr rfl fun i _ => ?_
  have hp := state_word u v (P.free i)
  rw [state,Program.value_word] at hp
  have hm := map_multiset_prod (embed α) ((P.done i).map (liftSlot u v))
  rw [Multiset.map_map] at hm
  rw [hp,← hm,mul_right_comm,RingHom.comp_apply,← map_mul,evaluate_word,mul_right_comm]

theorem state_finish (P : Program α β) :
    read u (fst (state u v P)) = P.finish C u :=
  (congrArg fst (evaluate_state u v P)).trans (first_finish u v P)

theorem state_variation (P : Program α β) :
    read v (fst (state u v P)) + read u (snd (state u v P)) = variation P u v :=
  (congrArg snd (evaluate_state u v P)).trans (second_finish u v P)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
