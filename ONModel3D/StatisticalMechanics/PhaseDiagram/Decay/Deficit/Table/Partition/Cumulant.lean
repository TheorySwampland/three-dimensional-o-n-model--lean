module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Exponential
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Base.Tensor

/-! Moments and joint cumulants determine each other, and the cumulants are the
logarithm of the moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

open Finset
open Series

variable {ι K : Type*} [DecidableEq ι] [CommRing K]

/-- The logarithm of `1 + m`, as a sum over partitions. -/
def loga (m : Series ι K) : Series ι K := fun B =>
  ∑ π : Finpartition B, (-1) ^ (#π.parts - 1) * ((#π.parts - 1).factorial : K) *
    ∏ A ∈ π.parts, m A

/-- The inverse of `1 + m`, as a sum over partitions. -/
def inver (m : Series ι K) : Series ι K := fun B =>
  ∑ π : Finpartition B, (-1) ^ #π.parts * ((#π.parts).factorial : K) * ∏ A ∈ π.parts, m A

/-- The value one at the empty set. -/
def unital (m : Series ι K) : Series ι K := fun B => if B = ∅ then 1 else m B

theorem unital_empty (m : Series ι K) : unital m ∅ = 1 := ite_eq_left rfl

theorem unital_nonempty (m : Series ι K) {B : Finset ι} (h : B ≠ ∅) : unital m B = m B :=
  ite_eq_right h

theorem mul_part (m : Finset ι → K) {P : Finset (Finset ι)} {A : Finset ι} (hA : A ∈ P) :
    m A * ∏ C ∈ P.erase A, m C = ∏ C ∈ P, m C := mul_prod_erase P m hA

theorem inver_empty (m : Series ι K) : inver m ∅ = 1 := by
  rw [inver, Fintype.sum_unique, parts_empty, card_empty, pow_zero, Nat.factorial_zero,
    Nat.cast_one, one_mul, one_mul]
  exact prod_empty

theorem inver_mul (m : Series ι K) : inver m * unital m = 1 := by
  rw [mul_comm]
  ext B
  rw [Series.mul_apply, Series.one_apply]
  split_ifs with h
  · subst h
    simp [unital, inver_empty]
  have k : inver m B = ∑ A ∈ B.powerset.erase ∅, -(m A * inver m (B \ A)) := by
    have e := sum_mark B fun A P => -(m A * ((-1) ^ #P * ((#P).factorial : K) * ∏ C ∈ P, m C))
    simp only [sum_neg_distrib, ← mul_sum] at e
    rw [sum_neg_distrib]
    simp only [inver] at e ⊢
    rw [← e, ← sum_neg_distrib]
    refine sum_congr rfl fun π _ => ?_
    have n : 0 < #π.parts := card_pos.2 (π.parts_nonempty h)
    have (A : Finset ι) (hA : A ∈ π.parts) :
        m A * ((-1) ^ #(π.parts.erase A) * ((#(π.parts.erase A)).factorial : K) *
          ∏ C ∈ π.parts.erase A, m C) =
        (-1) ^ (#π.parts - 1) * ((#π.parts - 1).factorial : K) * ∏ C ∈ π.parts, m C := by
      rw [← mul_part m hA, card_erase_of_mem hA]; ring
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero n.ne'
    rw [hc, Nat.succ_sub_one, Nat.succ_eq_add_one, Nat.factorial_succ, pow_succ]
    push_cast; ring
  rw [← sum_erase_add _ _ (empty_mem_powerset B), sdiff_empty, k, sum_neg_distrib,
    unital_empty, one_mul, ← sub_eq_add_neg, sub_eq_zero]
  refine sum_congr rfl fun A hA => ?_
  rw [unital_nonempty m (mem_erase.1 hA).1]

theorem slot_loga {a : ι} {B : Finset ι} (m : Series ι K) (h : a ∉ B) :
    loga m (insert a B) = (slot a m * inver m) B := by
  rw [loga, sum_insert_part h
    (fun A P => m A * ((-1) ^ #P * ((#P).factorial : K) * ∏ C ∈ P, m C))
    (fun P => (-1) ^ (#P - 1) * ((#P - 1).factorial : K) * ∏ C ∈ P, m C)
    fun π A hA _ => by rw [← mul_part m hA, card_erase_of_mem hA]; ring, Series.mul_apply]
  refine sum_congr rfl fun S hS => ?_
  rw [slot_apply m fun k => h (mem_powerset.1 hS k), ← mul_sum]; rfl

/-- The exponential of the logarithm. -/
theorem expo_loga (m : Series ι K) : expo (loga m) = unital m := by
  refine (eq_expo (unital_empty m) fun a B h => ?_).symm
  have e : (slot a (loga m) * unital m) B = (slot a m * inver m * unital m) B :=
    Series.mul_congr (fun S hS => by
      have n : a ∉ S := fun k => h (hS k)
      rw [slot_apply _ n, slot_loga _ n]) fun _ _ => rfl
  rw [e, mul_assoc, inver_mul, mul_one, slot_apply _ h]
  exact unital_nonempty m (insert_nonempty a B).ne_empty

/-- The logarithm of the exponential. -/
theorem loga_expo (κ : Series ι K) {B : Finset ι} (hB : B.Nonempty) : loga (expo κ) B = κ B :=
  expo_injective (by
    rw [expo_loga]; ext B
    rw [unital]; split_ifs with h
    · rw [h, expo_empty]
    · rfl) B hB

open Tensor

variable {Ω : Type} {J : Type} [DecidableEq J]

/-- The mixed moments of a family of functions. -/
def moment (E : (Ω → ℝ) → ℝ) (f : J → Ω → ℝ) : Series J ℝ := fun B => E fun ω => ∏ i ∈ B, f i ω

/-- The joint cumulants of a family of functions as one function of finite sets. -/
def cumul (E : (Ω → ℝ) → ℝ) (f : J → Ω → ℝ) : Series J ℝ := loga (moment E f)

theorem cumul_apply (E : (Ω → ℝ) → ℝ) (f : J → Ω → ℝ) (B : Finset J) :
    cumul E f B = cumulant E f B := rfl

theorem removal_eq (κ : Finset J → ℝ) : removal κ = expo (-κ : Series J ℝ) := rfl

/-- The moments are the sums over all partitions of the products of the cumulants. -/
theorem expo_cumulant {E : (Ω → ℝ) → ℝ} (h : E (fun _ => 1) = 1) (f : J → Ω → ℝ) :
    expo (cumul E f) = moment E f := by
  rw [cumul, expo_loga]
  ext B
  rw [unital]; split_ifs with k
  · simp [k, moment, h]
  · rfl

theorem moment_eq {E : (Ω → ℝ) → ℝ} (h : E (fun _ => 1) = 1) (f : J → Ω → ℝ) (B : Finset J) :
    (E fun ω => ∏ i ∈ B, f i ω) = ∑ π : Finpartition B, ∏ A ∈ π.parts, cumulant E f A :=
  (congrFun (expo_cumulant h f) B).symm

/-- A function with the moments as its exponential is the table of cumulants. -/
theorem cumulant_unique {E : (Ω → ℝ) → ℝ} (h : E (fun _ => 1) = 1) (f : J → Ω → ℝ)
    {κ : Series J ℝ} (hκ : expo κ = moment E f) {B : Finset J} (hB : B.Nonempty) :
    cumulant E f B = κ B :=
  expo_injective ((expo_cumulant h f).trans hκ.symm) B hB

theorem removal_mul_moment {E : (Ω → ℝ) → ℝ} (h : E (fun _ => 1) = 1) (f : J → Ω → ℝ) :
    expo (-cumul E f) * moment E f = 1 := by
  rw [← expo_cumulant h]; exact expo_neg_mul _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
end
