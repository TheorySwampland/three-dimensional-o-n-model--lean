module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Piece
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-! Open a marked diagram into a finite signed family. Each choice has
one list of free legs and a list of finished factors. A cut records the
free legs as an ordinary word and starts a new list. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut

open Finset
open scoped Classical

abbrev Slot (α β : Type) := Multiset α ⊕ β

structure Program (α β : Type) where
  I : Type
  [finite : Fintype I]
  weight : I → ℝ
  free : I → Multiset α
  done : I → Multiset (Slot α β)

attribute [instance] Program.finite

namespace Program

variable {α β ι : Type} [Fintype ι]

def word (w : Multiset α) : Program α β where
  I := Unit
  weight _ := 1
  free _ := w
  done _ := 0

def gate (b : β) : Program α β where
  I := Unit
  weight _ := 1
  free _ := 0
  done _ := {.inr b}

def close (P : Program α β) : Program α β where
  I := P.I
  weight := P.weight
  free _ := 0
  done i := (Sum.inl (P.free i)) ::ₘ P.done i

def sub (P Q : Program α β) : Program α β where
  I := P.I ⊕ Q.I
  weight := Sum.elim P.weight (fun i => -Q.weight i)
  free := Sum.elim P.free Q.free
  done := Sum.elim P.done Q.done

def mul (P Q : Program α β) : Program α β where
  I := P.I × Q.I
  weight i := P.weight i.1 * Q.weight i.2
  free i := P.free i.1 + Q.free i.2
  done i := P.done i.1 + Q.done i.2

def combine (w : ι → ℝ) (P : ι → Program α β) : Program α β where
  I := Σ i, (P i).I
  weight i := w i.1 * (P i.1).weight i.2
  free i := (P i.1).free i.2
  done i := (P i.1).done i.2

def join (P : ι → Program α β) : Program α β where
  I := ∀ i, (P i).I
  weight x := ∏ i, (P i).weight (x i)
  free x := ∑ i, (P i).free (x i)
  done x := ∑ i, (P i).done (x i)

omit [Fintype ι] in
theorem map_sum_multiset {γ : Type*} (f : α → γ) (s : Finset ι) (u : ι → Multiset α) :
    (∑ i ∈ s, u i).map f = ∑ i ∈ s, (u i).map f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,Multiset.map_add,ih]

variable {K : Type*} [CommRing K] (c : ℝ →+* K) (f : α → K) (g : Slot α β → K)

def value (P : Program α β) : K :=
  ∑ i, c (P.weight i) * ((P.free i).map f).prod * ((P.done i).map g).prod

theorem value_word (w : Multiset α) : value c f g (word w) = (w.map f).prod := by
  simp +instances [value,word]

theorem value_gate (b : β) : value c f g (gate b) = g (.inr b) := by
  simp +instances [value,gate]

theorem value_close (P : Program α β) :
    value c f g P.close = ∑ i, c (P.weight i) * g (.inl (P.free i)) * ((P.done i).map g).prod := by
  simp +instances only [value,close,Multiset.map_zero,Multiset.prod_zero,mul_one,
    Multiset.map_cons,Multiset.prod_cons,mul_assoc]

theorem value_sub (P Q : Program α β) :
    value c f g (P.sub Q) = value c f g P - value c f g Q := by
  simp +instances only [value,sub,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,map_neg,
    neg_mul,sum_neg_distrib,sub_eq_add_neg]

theorem value_mul (P Q : Program α β) :
    value c f g (P.mul Q) = value c f g P * value c f g Q := by
  simp +instances only [value,mul,Fintype.sum_prod_type,map_mul,Multiset.map_add,Multiset.prod_add]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ac_rfl

theorem value_combine (w : ι → ℝ) (P : ι → Program α β) :
    value c f g (combine w P) = ∑ i, c (w i) * value c f g (P i) := by
  simp +instances only [value,combine,Fintype.sum_sigma,map_mul,mul_sum,mul_assoc]

theorem value_join (P : ι → Program α β) :
    value c f g (join P) = ∏ i, value c f g (P i) := by
  simp +instances only [value,join,Fintype.prod_sum,map_prod,map_sum_multiset,Multiset.prod_sum,
    prod_mul_distrib]

end Program

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut
end
