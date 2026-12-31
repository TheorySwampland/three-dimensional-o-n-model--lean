module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Piece

/-! Count occurrences of a specified leg across the free word and every closed factor of each summand. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source

open Finset
open Speed.Depth.Radial.Magnetic.Word.Cut (Program Wall)
open Speed.Depth.Radial.Magnetic.Word
open scoped Classical

variable {α β ι κ : Type} {t : α} {P Q : Program α β} {m n : ℕ}

def visits (t : α) : Cut.Slot α β → ℕ
  | .inl w => w.count t
  | .inr _ => 0

def Degree (t : α) (P : Program α β) (n : ℕ) : Prop :=
  ∀ i, (P.free i).count t + ((P.done i).map (visits t)).sum = n

theorem Degree.factors (h : Degree t P n) (i : P.I) :
    ((P.factors i).map (visits t)).sum = n := by
  rw [Program.factors,Multiset.map_cons,Multiset.sum_cons,visits,h i]

theorem Degree.word (t : α) (w : Multiset α) :
    Degree t (Program.word (β := β) w) (w.count t) := by
  intro i
  simp +instances [Program.word]

theorem Degree.gate (t : α) (b : β) : Degree t (Program.gate b) 0 := by
  intro i
  simp +instances [Program.gate,visits]

theorem Degree.close (h : Degree t P n) : Degree t P.close n := by
  intro i
  change (0 : Multiset α).count t + ((P.factors i).map (visits t)).sum = n
  rw [Multiset.count_zero,zero_add]
  exact h.factors i

theorem Degree.sub (h : Degree t P n) (h' : Degree t Q n) : Degree t (P.sub Q) n := by
  intro i
  cases i with
  | inl i => exact h i
  | inr i => exact h' i

theorem Degree.mul (h : Degree t P m) (h' : Degree t Q n) : Degree t (P.mul Q) (m+n) := by
  intro i
  simp +instances only [Program.mul,Multiset.count_add,Multiset.map_add,Multiset.sum_add]
  rw [add_add_add_comm,h i.1,h' i.2]

theorem Degree.combine [Fintype ι] (u : ι → ℝ) {P : ι → Program α β}
    (h : ∀ i, Degree t (P i) n) : Degree t (Program.combine u P) n :=
  fun i => h i.1 i.2

private theorem count_sum (t : α) (s : Finset ι) (f : ι → Multiset α) :
    (∑ i ∈ s, f i).count t = ∑ i ∈ s, (f i).count t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,Multiset.count_add,ih]

theorem Degree.join [Fintype ι] {P : ι → Program α β} {d : ι → ℕ}
    (h : ∀ i, Degree t (P i) (d i)) : Degree t (Program.join P) (∑ i, d i) := by
  intro x
  simp +instances only [Program.join,count_sum,Program.map_sum_multiset,Multiset.sum_sum]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => h i (x i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source
end
