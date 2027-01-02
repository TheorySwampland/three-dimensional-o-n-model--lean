module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Finish

/-! Keep the unclosed word as a monomial. Its coefficient has two
components so that variation of a completed piece is still visible
when more words are attached. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut WordJet PowerSeries TrivSqZeroExt
open scoped Classical

variable {α β κ : Type}

abbrev Space (α : Type) := Free.Space Direction α

def embed (α : Type) : DualNumber Direction →+* DualNumber (Space α) where
  toFun z := (algebraMap Direction _ (fst z), algebraMap Direction _ (snd z))
  map_zero' := by
    apply TrivSqZeroExt.ext <;> simp only [fst_mk,snd_mk,fst_zero,snd_zero,map_zero]
  map_one' := by
    apply TrivSqZeroExt.ext <;> simp only [fst_mk,snd_mk,fst_one,snd_one,map_one,map_zero]
  map_add' x y := by
    apply TrivSqZeroExt.ext <;> simp only [fst_mk,snd_mk,fst_add,snd_add,map_add] <;> rfl
  map_mul' x y := by
    apply TrivSqZeroExt.ext <;>
      simp only [fst_mk,snd_mk,fst_mul,DualNumber.snd_mul,map_mul,map_add] <;> rfl

def token (a : α) : DualNumber (Space α) := inl (Free.token Direction a)

def read (u : Slot α β → Direction) : Space α →ₗ[Direction] Direction :=
  Free.functional fun w => u (.inl w)

def state (u v : Slot α β → Direction) (P : Program α β) : DualNumber (Space α) :=
  P.value ((embed α).comp constants) token ((embed α) ∘ liftSlot u v)

variable (u v : Slot α β → Direction)

theorem state_mul (A P : Program α β) :
    state u v (A.mul P) = state u v A * state u v P :=
  Program.value_mul ..

theorem state_word (w : Multiset α) :
    state u v (Program.word w) = inl ((w.map (Free.token Direction)).prod) := by
  rw [state,Program.value_word]
  have h := map_multiset_prod (inlHom (Space α) (Space α)) (w.map (Free.token Direction))
  rw [Multiset.map_map] at h
  exact h.symm

theorem read_word (w : Multiset α) :
    read u ((w.map (Free.token Direction)).prod) = u (.inl w) := by
  simpa only [read,Function.comp_id,Multiset.map_id] using
    Free.functional_product (fun s => u (.inl s)) id w

theorem state_plain {P : Program α β} (h : P.plain) :
    snd (state u v P) = 0 := by
  rw [state,Program.value,snd_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [h,Multiset.map_zero,Multiset.prod_zero,mul_one]
  change snd (embed α (constants _) * _) = _
  have hp := state_word u v (P.free i)
  rw [state,Program.value_word] at hp
  rw [hp,DualNumber.snd_mul,snd_inl,mul_zero,zero_add]
  change algebraMap Direction _ 0 * _ = 0
  rw [map_zero,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
