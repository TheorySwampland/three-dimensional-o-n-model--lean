module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Rank
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic

/-! Choose a radial boundary for each disclosure number.
Moving to a later task in the same window keeps the task
inside whenever its predecessor was inside. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Trial (Joint)
open scoped Classical
open Critical (mem_box_norm)
open Critical.Cut (box_subset)

variable {Ω Θ U V C E : Type} {s m R R' p l L L' n : ℕ}
    {W : Tape Ω Θ U V C E s m R} {t : Θ}
variable {H : ℕ} {f : Task s R → ℕ} {r : Sequence s R n}

def Active (H l : ℕ) (f : Task s R → ℕ) (e : Task s R) : Prop :=
  ∃ b : ℕ, e.2.val ∈ box b ∧ b+(H-f e)*l ≤ 3*R

structure Schedule (W : Tape Ω Θ U V C E s m R) (p l : ℕ) (t : Θ)
    (H : ℕ) (f : Task s R → ℕ) (r : Sequence s R n) : Prop extends Ranked W p l t H f where
  appears : ∀ e, Active H l f e ↔ ∃ j, r.task j = e
  sorted : ∀ i j, f (r.task i) < f (r.task j) → i < j

private theorem enumerate {X : Type} [Fintype X] (a : X → ℕ) :
    ∃ b : Fin (Fintype.card X) ≃ X, ∀ i j, a (b i) < a (b j) → i < j := by
  let f : X → ℕ ×ₗ Fin (Fintype.card X) := fun x => toLex (a x,Fintype.equivFin X x)
  have hf : Function.Injective f := fun x y h =>
    (Fintype.equivFin X).injective (congrArg Prod.snd (congrArg ofLex h))
  let _ : LinearOrder X := LinearOrder.lift' f hf
  let e := Fintype.orderIsoFinOfCardEq X rfl
  refine ⟨e.toEquiv,fun i j hij => e.lt_iff_lt.mp ?_⟩
  change f (e i) < f (e j)
  exact Prod.Lex.toLex_lt_toLex.mpr (.inl hij)

theorem Ranked.schedule (h : Ranked W p l t H f) :
    ∃ (n : ℕ) (r : Sequence s R n), Schedule W p l t H f r := by
  let X := {e // Active H l f e}
  obtain ⟨b,hb⟩ := enumerate (fun e : X => f e.val)
  let a := fun i => (b i).val
  have ha : Function.Injective a := Subtype.val_injective.comp b.injective
  refine ⟨Fintype.card X,⟨a,ha⟩,h,?_,hb⟩
  intro e
  constructor
  · intro he
    exact ⟨b.symm ⟨e,he⟩,congrArg Subtype.val (b.apply_symm_apply ⟨e,he⟩)⟩
  rintro ⟨i,rfl⟩
  exact (b i).property

namespace Schedule

variable (h : Schedule W p l t H f r)

include h

theorem active (i : Fin n) : Active H l f (r.task i) := (h.appears _).mpr ⟨i,rfl⟩

theorem center (i : Fin n) : (r.task i).2.val ∈ box (3*R) := by
  obtain ⟨b,hb,hb'⟩ := h.active i
  exact box_subset (show b ≤ 3*R by omega) hb

theorem free {e : Task s R} {b : ℕ} (he : e.2.val ∈ box b) (hb : b+H*l ≤ 3*R) :
    ¬ r.shared e := by
  have hd := Nat.mul_le_mul_right l (Nat.sub_le H (f e))
  have ha : Active H l f e := ⟨b,he,by omega⟩
  obtain ⟨i,hi⟩ := (h.appears e).mp ha
  exact fun hn => Nat.not_lt_zero _ (hn i hi)

theorem room {a e : Task s R} (ha : f a < f e) :
    (H-f e)*l+l ≤ (H-f a)*l := by
  rw [← Nat.succ_mul]
  have := h.bound e
  exact Nat.mul_le_mul_right _ (by omega)

theorem compatible : r.Compatible W p l t := by
  intro i a ha
  constructor
  · intro hx
    rcases W.past_total p t (r.task i) a with he|he|he
    · exact he
    · exact (Nat.lt_irrefl _ (hx i he)).elim
    have hl := h.before _ _ (reverse_window ha) he
    obtain ⟨b,hb,hb'⟩ := h.active i
    have ht := h.room hl
    have hy : Active H l f a := ⟨l+b,reach ha hb le_rfl,by omega⟩
    obtain ⟨j,hj⟩ := (h.appears a).mp hy
    rw [← hj] at hl
    exact (not_lt_of_ge (h.sorted i j hl).le (hx j hj)).elim
  intro he j hj
  have hb := h.before _ _ ha he
  rw [← hj] at hb
  exact h.sorted _ _ hb

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
