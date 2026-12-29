module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Module.Basic

/-! A finite difference over more shells than the order vanishes.
A summand has degree at most k if it reads at most k deletion flags.
The predicate also contains arbitrary sums of such summands. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Finset
open scoped Classical

variable {I E F G : Type*} {k l : ℕ}

def Uses (S : Finset I) (f : Finset I → E) : Prop :=
  ∀ U V, (∀ i ∈ S, i ∈ U ↔ i ∈ V) → f U = f V

inductive Degree [Add E] (k : ℕ) : (Finset I → E) → Prop
  | basic {f : Finset I → E} (S : Finset I) (hs : S.card ≤ k) (h : Uses S f) : Degree k f
  | add {f g : Finset I → E} (hf : Degree k f) (hg : Degree k g) : Degree k (f+g)

variable [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
    {f g : Finset I → E} {u : Finset I → F}

theorem Degree.const (k : ℕ) (a : E) : Degree (I := I) k (fun _ => a) :=
  .basic ∅ (by simp) (fun _ _ _ => rfl)

theorem Degree.map (h : Degree k f) (L : E → F) (ha : ∀ x y, L (x+y) = L x + L y) :
    Degree k (fun S => L (f S)) := by
  induction h with
  | basic S hs h => exact .basic S hs fun U V e => congrArg L (h U V e)
  | add h h' ih ih' =>
    simp only [Pi.add_apply,ha]
    exact ih.add ih'

theorem Degree.sub (hf : Degree k f) (hg : Degree k g) : Degree k (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add (hg.map Neg.neg (fun _ _ => neg_add _ _))

theorem Degree.sum {J : Type*} (s : Finset J) (a : J → Finset I → E)
    (h : ∀ i ∈ s, Degree k (a i)) : Degree k (fun U => ∑ i ∈ s, a i U) := by
  rw [show (fun U => ∑ i ∈ s, a i U) = ∑ i ∈ s, a i by ext; simp]
  exact sum_induction _ _ (fun _ _ => Degree.add) (Degree.const k 0) h

theorem Degree.combine (hf : Degree k f) (hg : Degree l u) (L : E → F → G)
    (ha : ∀ x y z, L (x+y) z = L x z + L y z)
    (hb : ∀ x y z, L x (y+z) = L x y + L x z) :
    Degree (k+l) (fun S => L (f S) (u S)) := by
  induction hf with
  | add h h' ih ih' =>
    simp only [Pi.add_apply,ha]
    exact ih.add ih'
  | basic S hs h =>
    induction hg with
    | add h h' ih ih' =>
      simp only [Pi.add_apply,hb]
      exact ih.add ih'
    | basic T ht h' =>
      refine .basic (S ∪ T) ((card_union_le _ _).trans (Nat.add_le_add hs ht))
        (fun U V e => congrArg₂ L (h U V ?_) (h' U V ?_))
      · exact fun i hi => e i (mem_union_left _ hi)
      exact fun i hi => e i (mem_union_right _ hi)

theorem Degree.alternating (hf : Degree k f) (S : Finset I) (hS : k < S.card) :
    ∑ U ∈ S.powerset, ((-1:ℤ)^U.card) • f U = 0 := by
  induction hf with
  | add h h' ih ih' => simp only [Pi.add_apply,smul_add,sum_add_distrib,ih,ih',add_zero]
  | @basic f T ht h =>
    obtain ⟨i,hi,hi'⟩ := not_subset.mp (show ¬S ⊆ T from
      fun e => hS.not_ge ((card_le_card e).trans ht))
    have he (U : Finset I) (hU : U ∈ (S.erase i).powerset) :
        ((-1:ℤ)^(insert i U).card) • f (insert i U) = -(((-1:ℤ)^U.card) • f U) := by
      have h₀ : i ∉ U := fun he => notMem_erase _ _ (mem_powerset.mp hU he)
      have hv := h (insert i U) U fun j hj =>
        mem_insert.trans (or_iff_right (show j ≠ i from fun e => hi' (e ▸ hj)))
      rw [hv,card_insert_of_notMem h₀,pow_succ,mul_neg_one,neg_smul]
    conv_lhs => rw [← insert_erase hi,sum_powerset_insert (notMem_erase _ _)]
    rw [sum_congr (s₁ := (S.erase i).powerset) rfl he,sum_neg_distrib,add_neg_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
