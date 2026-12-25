module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Ring

/-! Functions of finite sets with the product over ordered splittings, the
multilinear part of formal power series. slow/stratum.md, the expansion of
`exp (V (t+w) - V t - V w)`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

open Finset

variable {ι K : Type*}

/-- Functions of finite sets, multiplied by splitting the set in two. -/
def Series (ι K : Type*) : Type _ := Finset ι → K

namespace Series

@[ext] protected theorem ext {F G : Series ι K} (h : ∀ B, F B = G B) : F = G := funext h

variable [CommRing K] [DecidableEq ι]

/-- The product over ordered splittings. -/
def conv (F G : Series ι K) : Series ι K := fun B => ∑ S ∈ B.powerset, F S * G (B \ S)

theorem conv_comm (F G : Series ι K) : conv F G = conv G F := by
  ext B
  refine sum_bij' (fun S _ => B \ S) (fun S _ => B \ S) ?_ ?_ ?_ ?_ ?_
  · intro S _; simp
  · intro S _; simp
  · intro S hS; exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 hS)
  · intro S hS; exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 hS)
  · intro S hS; rw [Finset.sdiff_sdiff_eq_self (mem_powerset.1 hS), mul_comm]

theorem conv_assoc (F G H : Series ι K) : conv (conv F G) H = conv F (conv G H) := by
  ext B
  simp only [conv, sum_mul, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2, p.1 \ p.2⟩) (fun p _ => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, T⟩ h
    simp only [mem_sigma, mem_powerset] at h ⊢
    exact ⟨h.2.trans h.1, sdiff_subset_sdiff h.1 le_rfl⟩
  · rintro ⟨T, U⟩ h
    simp only [mem_sigma, mem_powerset] at h ⊢
    exact ⟨union_subset h.1 (h.2.trans sdiff_subset), subset_union_left⟩
  · rintro ⟨S, T⟩ h
    simp only [mem_sigma, mem_powerset] at h
    simp [union_sdiff_of_subset h.2]
  · rintro ⟨T, U⟩ h
    simp only [mem_sigma, mem_powerset] at h
    have : Disjoint T U := disjoint_of_subset_right h.2 disjoint_sdiff
    simp [union_sdiff_cancel_left this]
  · rintro ⟨S, T⟩ h
    simp only [mem_sigma, mem_powerset] at h
    have : (B \ T) \ (S \ T) = B \ S := by
      ext i; simp only [mem_sdiff]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, fun d => c ⟨d, b⟩⟩
      · rintro ⟨a, b⟩; exact ⟨⟨a, fun d => b (h.2 d)⟩, fun c => b c.1⟩
    simp only [this]
    ring

theorem one_conv (F : Series ι K) : conv (fun B => if B = ∅ then 1 else 0) F = F := by
  ext B
  refine (sum_eq_single_of_mem ∅ (empty_mem_powerset B) ?_).trans ?_
  rotate_left
  · simp
  · intro S _ hS; simp [hS]

theorem conv_add (F G H : Series ι K) :
    conv F (fun B => G B + H B) = fun B => conv F G B + conv F H B := by
  ext B; simp [conv, mul_add, sum_add_distrib]

instance : Add (Series ι K) := ⟨fun F G B => F B + G B⟩
instance : Zero (Series ι K) := ⟨fun _ => 0⟩
instance : Neg (Series ι K) := ⟨fun F B => -F B⟩
instance : Mul (Series ι K) := ⟨conv⟩
instance : One (Series ι K) := ⟨fun B => if B = ∅ then 1 else 0⟩

instance : CommRing (Series ι K) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := funext fun _ => add_assoc _ _ _
  zero_add _ := funext fun _ => zero_add _
  add_zero _ := funext fun _ => add_zero _
  add_comm _ _ := funext fun _ => add_comm _ _
  neg_add_cancel _ := funext fun _ => neg_add_cancel _
  mul_assoc := conv_assoc
  mul_comm := conv_comm
  one_mul := one_conv
  mul_one F := (conv_comm _ _).trans (one_conv F)
  left_distrib := conv_add
  right_distrib F G H := by
    refine (conv_comm _ _).trans ((conv_add H F G).trans ?_)
    ext B
    exact congrArg₂ (· + ·) (congrFun (conv_comm H F) B) (congrFun (conv_comm H G) B)
  zero_mul F := funext fun B => sum_eq_zero fun S _ => zero_mul _
  mul_zero F := funext fun B => sum_eq_zero fun S _ => mul_zero _

protected theorem mul_apply (F G : Series ι K) (B : Finset ι) :
    (F * G) B = ∑ S ∈ B.powerset, F S * G (B \ S) := rfl

protected theorem one_apply (B : Finset ι) :
    (1 : Series ι K) B = if B = ∅ then 1 else 0 := rfl

omit [DecidableEq ι] in
@[simp] protected theorem add_apply (F G : Series ι K) (B : Finset ι) :
    (F + G) B = F B + G B := rfl
omit [DecidableEq ι] in
@[simp] protected theorem neg_apply (F : Series ι K) (B : Finset ι) : (-F) B = -F B := rfl
omit [DecidableEq ι] in
@[simp] protected theorem zero_apply (B : Finset ι) : (0 : Series ι K) B = 0 := rfl
@[simp] protected theorem sub_apply (F G : Series ι K) (B : Finset ι) :
    (F - G) B = F B - G B := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; rfl

protected theorem sum_apply {α : Type*} (s : Finset α) (F : α → Series ι K) (B : Finset ι) :
    (∑ i ∈ s, F i) B = ∑ i ∈ s, F i B := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, Series.add_apply, ih]

protected theorem mul_congr {F F' G G' : Series ι K} {B : Finset ι}
    (hF : ∀ S ⊆ B, F S = F' S) (hG : ∀ S ⊆ B, G S = G' S) : (F * G) B = (F' * G') B :=
  sum_congr rfl fun S hS => by
    rw [hF S (mem_powerset.1 hS), hG _ sdiff_subset]

theorem mul_empty (F G : Series ι K) : (F * G) ∅ = F ∅ * G ∅ := by simp [Series.mul_apply]

/-- The derivative in one slot. -/
def slot (a : ι) (F : Series ι K) : Series ι K := fun B => if a ∈ B then 0 else F (insert a B)

theorem slot_apply {a : ι} {B : Finset ι} (F : Series ι K) (h : a ∉ B) :
    slot a F B = F (insert a B) := ite_eq_right h

theorem slot_add (a : ι) (F G : Series ι K) : slot a (F + G) = slot a F + slot a G := by
  ext B; simp only [slot, Series.add_apply]; split <;> simp

/-- The product rule. -/
theorem mul_insert {a : ι} {B : Finset ι} (F G : Series ι K) (h : a ∉ B) :
    (F * G) (insert a B) = (slot a F * G + F * slot a G) B := by
  rw [Series.mul_apply, sum_powerset_insert h, add_comm, Series.add_apply, Series.mul_apply,
    Series.mul_apply]
  congr 1
  · refine sum_congr rfl fun S hS => ?_
    have hS := mem_powerset.1 hS
    rw [slot_apply F fun k => h (hS k), insert_sdiff_insert, sdiff_insert_of_notMem h]
  · refine sum_congr rfl fun S hS => ?_
    have hS := mem_powerset.1 hS
    rw [slot_apply G fun k => h (sdiff_subset k), insert_sdiff_of_notMem _ fun k => h (hS k)]

/-- The restriction to the sets with a property. -/
def cut (p : Finset ι → Prop) [DecidablePred p] (F : Series ι K) : Series ι K :=
  fun B => if p B then F B else 0

end Series

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
end
