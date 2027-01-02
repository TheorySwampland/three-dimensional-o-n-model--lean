module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Split

/-! A wall in the unfinished state leaves its inside template open
and closes its outside template against the incoming state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut WordJet PowerSeries TrivSqZeroExt
open scoped Classical

variable {α β κ : Type} [Fintype κ] (u v : Slot α β → Direction)

theorem embed_finish (P : Program α β) :
    P.finish ((embed α).comp constants) ((embed α) ∘ liftSlot u v) =
      embed α (P.finish constants (liftSlot u v)) := by
  simp only [Program.finish,map_sum,map_mul,map_multiset_prod,Multiset.map_map,
    RingHom.comp_apply,Function.comp_apply]

theorem state_erase (W : Wall α β κ) (P : Program α β) :
    state u v (W.erase P) = state u v P -
      ∑ q : κ × κ, state u v (W.inside q.1) *
        embed α (liftSlot u v (.inr (W.key q.1 q.2)) *
          ((W.outside q.2).mul P).finish constants (liftSlot u v)) := by
  unfold state
  rw [Wall.value_erase,Fintype.sum_prod_type]
  simp only [embed_finish,Function.comp_apply,map_mul,mul_sum]

theorem read_scalar (r : Direction) (X Y : Space α) :
    read u (X * (Y * algebraMap Direction _ r)) = read u (X * Y) * r := by
  rw [← mul_assoc,mul_comm _ (algebraMap Direction _ r),← Algebra.smul_def,
    map_smul,smul_eq_mul,mul_comm]

theorem read_erase (t : Slot α β → Direction) (W : Wall α β κ) (P : Program α β) (X : Space α) :
    read t (X * fst (state u v (W.erase P))) = read t (X * fst (state u v P)) -
      ∑ q : κ × κ, read t (X * fst (state u v (W.inside q.1))) *
        u (.inr (W.key q.1 q.2)) * ((W.outside q.2).mul P).finish C u := by
  rw [state_erase,fst_sub,fst_sum,mul_sub,mul_sum,map_sub,map_sum]
  refine congrArg (_ - ·) (sum_congr rfl fun q _ => ?_)
  rw [fst_mul,first_embed,fst_mul,first_finish,read_scalar,← mul_assoc]
  rfl

theorem closed_erase (W : Wall α β κ) (A P : Program α β)
    (h : ∀ i, (W.inside i).plain) :
    closed u v (W.erase P) A = closed u v P A -
      ∑ q : κ × κ,
        let k := Sum.inr (W.key q.1 q.2)
        let R := (W.outside q.2).mul P
        (A.mul (W.inside q.1)).finish C u *
          (u k * variation R u v + v k * R.finish C u) := by
  rw [closed,closed,state_erase,snd_sub,snd_sum,mul_sub,mul_sum,map_sub,map_sum]
  refine congrArg (_ - ·) (sum_congr rfl fun q _ => ?_)
  rw [DualNumber.snd_mul,state_plain _ _ (h q.1),zero_mul,add_zero,second_embed,
    DualNumber.snd_mul,second_finish,first_finish,read_scalar,← fst_mul,← state_mul,state_finish]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
