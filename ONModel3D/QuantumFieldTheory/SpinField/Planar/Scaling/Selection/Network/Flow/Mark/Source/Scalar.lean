module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Operation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Tag

/-! Applying a scalar to a given input multiplies the open state by the corresponding power, whether that input is free or already closed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source

open Speed.Depth.Radial.Magnetic.Word
open scoped Classical

variable {α β ι J : Type} [CommRing J] [Algebra ℝ J]
    (L : Space J →ₗ[J] J) (a : α → Space J) (g : β → J)
    (t : α) (r : J)

def marked (z : α) : Space J := (if t = z then r else 1) • a z

omit [Algebra ℝ J] in
theorem marked_word (w : Multiset α) :
    (w.map (marked a t r)).prod = r^(w.count t) • (w.map a).prod := by
  induction w using Multiset.induction_on with
  | empty => simp
  | cons i w ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.prod_cons,ih,
      marked,smul_mul_assoc,mul_smul_comm,smul_smul,Multiset.count_cons,pow_add]
    split <;> simp [mul_comm]

omit [Algebra ℝ J] in
theorem marked_slot (v : Cut.Slot α β) :
    slot L (marked a t r) g v = r^(visits t v) * slot L a g v := by
  cases v with
  | inl w => rw [slot_open,slot_open,marked_word,map_smul,smul_eq_mul,visits]
  | inr k => rw [visits,pow_zero,one_mul]; rfl

omit [Algebra ℝ J] in
theorem marked_slots (w : Multiset (Cut.Slot α β)) :
    (w.map (slot L (marked a t r) g)).prod =
      r^((w.map (visits t)).sum) * (w.map (slot L a g)).prod := by
  induction w using Multiset.induction_on with
  | empty => simp
  | cons i w ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.sum_cons,
      Multiset.map_cons,Multiset.prod_cons,marked_slot,ih,pow_add]
    exact mul_mul_mul_comm _ _ _ _

variable {t} {P : Cut.Program α β} {n : ℕ}

theorem Degree.scalar (h : Degree t P n) :
    value L (marked a t r) g P = r^n • value L a g P := by
  rw [expansion,expansion,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [marked_word,marked_slots,smul_smul,smul_smul,← h i,pow_add]
  congr 1
  ac_rfl

theorem scale_inputs (s : Finset ι) (f : ι → α) (c : ι → J) (h : ∀ i, Degree (f i) P 1) :
    value L (fun z => (∏ i ∈ s, if f i = z then c i else 1) • a z) g P =
      (∏ i ∈ s, c i) • value L a g P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    let v (z) := (∏ j ∈ s, if f j = z then c j else 1) • a z
    have he : (fun z => (∏ j ∈ insert i s, if f j = z then c j else 1) • a z) =
        marked v (f i) (c i) := by
      funext z
      rw [Finset.prod_insert hi,marked,smul_smul]
    rw [he,(h i).scalar L v g,pow_one,Finset.prod_insert hi,mul_smul]
    exact congrArg (c i • ·) ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source
end
