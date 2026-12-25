module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Series
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Linarith

/-! The exponential of a function of finite sets as a sum over partitions, and
the functional equation `exp (κ + l) = exp κ * exp l`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

open Finset
open Series

variable {ι K M : Type*} [DecidableEq ι] [CommRing K] [AddCommMonoid M]

/-- The exponential, the sum over all partitions of the product over the parts. -/
def expo (κ : Series ι K) : Series ι K := fun B => ∑ π : Finpartition B, ∏ A ∈ π.parts, κ A

/-- Removing one part. -/
def remove {B : Finset ι} (π : Finpartition B) (A : Finset ι) (hA : A ∈ π.parts) :
    Finpartition (B \ A) :=
  π.ofSubset (parts := π.parts.erase A) (erase_subset _ _) <| by
    ext i
    simp only [mem_sup, mem_erase, id, mem_sdiff]
    constructor
    · rintro ⟨C, ⟨hCA, hC⟩, hi⟩
      exact ⟨π.subset hC hi, fun k => hCA (π.eq_of_mem_parts hC hA hi k)⟩
    · rintro ⟨hi, k⟩
      obtain ⟨C, hC, hiC⟩ := π.exists_mem hi
      exact ⟨C, ⟨fun e => k (e ▸ hiC), hC⟩, hiC⟩

@[simp] theorem remove_parts {B : Finset ι} (π : Finpartition B) (A : Finset ι)
    (hA : A ∈ π.parts) : (remove π A hA).parts = π.parts.erase A := rfl

/-- Partitions with one marked part. -/
theorem sum_mark (B : Finset ι) (f : Finset ι → Finset (Finset ι) → M) :
    ∑ π : Finpartition B, ∑ A ∈ π.parts, f A (π.parts.erase A) =
      ∑ A ∈ B.powerset.erase ∅, ∑ π : Finpartition (B \ A), f A π.parts := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p hp => ⟨p.2, remove p.1 p.2 (mem_sigma.1 hp).2⟩)
    (fun p hp => ⟨p.2.extend (b := p.1) (mem_erase.1 (mem_sigma.1 hp).1).1 sdiff_disjoint
      (sdiff_union_of_subset (mem_powerset.1 (mem_erase.1 (mem_sigma.1 hp).1).2)), p.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨π, A⟩ h
    have h := (mem_sigma.1 h).2
    simp only [mem_sigma, mem_erase, mem_powerset, mem_univ, and_true]
    exact ⟨π.ne_empty h, π.subset h⟩
  · rintro ⟨A, π⟩ h
    simp
  · rintro ⟨π, A⟩ h
    have h := (mem_sigma.1 h).2
    refine Sigma.ext (Finpartition.ext ?_) HEq.rfl
    simp [insert_erase h]
  · rintro ⟨A, π⟩ h
    refine Sigma.ext rfl (heq_of_eq (Finpartition.ext ?_))
    have h := (mem_erase.1 (mem_sigma.1 h).1).1
    have : A ∉ π.parts := fun k => by
      obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.1 h
      exact (mem_sdiff.1 (π.subset k hi)).2 hi
    simp [erase_insert this]
  · rintro ⟨π, A⟩ h
    rfl

/-- Partitions sorted by the part which contains a new element. -/
theorem sum_insert_part {a : ι} {B : Finset ι} (h : a ∉ B)
    (f : Finset ι → Finset (Finset ι) → K) (g : Finset (Finset ι) → K)
    (hg : ∀ π : Finpartition (insert a B), ∀ A ∈ π.parts, a ∈ A →
      g π.parts = f A (π.parts.erase A)) :
    ∑ π : Finpartition (insert a B), g π.parts =
      ∑ S ∈ B.powerset, ∑ π : Finpartition (B \ S), f (insert a S) π.parts := by
  have e := sum_mark (insert a B) (fun A P => if a ∈ A then f A P else 0)
  have l (π : Finpartition (insert a B)) :
      ∑ A ∈ π.parts, (if a ∈ A then f A (π.parts.erase A) else 0) = g π.parts := by
    obtain ⟨A, hA, ha⟩ := π.exists_mem (mem_insert_self a B)
    rw [sum_eq_single_of_mem A hA, ite_eq_left ha, hg π A hA ha]
    intro C hC hCA
    exact ite_eq_right fun k => hCA (π.eq_of_mem_parts hC hA k ha)
  simp only [l] at e
  rw [e, sum_erase _ (by simp), sum_powerset_insert h, sum_eq_zero, zero_add]
  · refine sum_congr rfl fun S hS => ?_
    have hS := mem_powerset.1 hS
    rw [insert_sdiff_insert, sdiff_insert_of_notMem h]
    simp
  · intro S hS
    have hS := mem_powerset.1 hS
    simp [show a ∉ S from fun k => h (hS k)]

instance : Unique (Finpartition (∅ : Finset ι)) := inferInstanceAs (Unique (Finpartition ⊥))

theorem parts_empty (π : Finpartition (∅ : Finset ι)) : π.parts = ∅ := by
  rw [Finpartition.parts_eq_empty_iff]; rfl

@[simp] theorem expo_empty (κ : Series ι K) : expo κ ∅ = 1 := by
  rw [expo, Fintype.sum_unique, parts_empty]; exact prod_empty

theorem expo_insert {a : ι} {B : Finset ι} (κ : Series ι K) (h : a ∉ B) :
    expo κ (insert a B) = (slot a κ * expo κ) B := by
  rw [expo, sum_insert_part h (fun A P => κ A * ∏ C ∈ P, κ C) (fun P => ∏ C ∈ P, κ C)
    fun π A hA _ => (mul_prod_erase _ _ hA).symm, Series.mul_apply]
  refine sum_congr rfl fun S hS => ?_
  rw [slot_apply κ fun k => h (mem_powerset.1 hS k), expo, mul_sum]

/-- The exponential is the only solution of its equation. -/
theorem eq_expo {κ F : Series ι K} (h0 : F ∅ = 1)
    (h : ∀ a B, a ∉ B → F (insert a B) = (slot a κ * F) B) : F = expo κ := by
  ext B
  induction B using Finset.strongInduction with
  | H B ih =>
    rcases B.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · rw [h0, expo_empty]
    · rw [← insert_erase ha, h _ _ (notMem_erase a B), expo_insert _ (notMem_erase a B)]
      exact Series.mul_congr (fun _ _ => rfl) fun S hS => ih S
        (lt_of_le_of_lt hS (erase_ssubset ha))

theorem expo_zero : expo (0 : Series ι K) = 1 :=
  (eq_expo (by simp [Series.one_apply]) fun a B _ => by
    rw [Series.one_apply, ite_eq_right (insert_nonempty a B).ne_empty, show slot a (0 : Series ι K) = 0 from by
      ext S; simp [slot], zero_mul, Series.zero_apply]).symm

theorem expo_add (κ l : Series ι K) : expo (κ + l) = expo κ * expo l := by
  refine (eq_expo (by simp [mul_empty]) fun a B h => ?_).symm
  have k (S : Finset ι) (hS : S ⊆ B) : a ∉ S := fun k => h (hS k)
  rw [mul_insert _ _ h, Series.add_apply,
    Series.mul_congr (F' := slot a κ * expo κ) (G' := expo l) (fun S hS => by
      rw [slot_apply _ (k S hS), expo_insert _ (k S hS)]) fun _ _ => rfl,
    Series.mul_congr (F' := expo κ) (G' := slot a l * expo l) (fun _ _ => rfl) (fun S hS => by
      rw [slot_apply _ (k S hS), expo_insert _ (k S hS)]), ← Series.add_apply,
    slot_add]
  exact congrArg (fun F : Series ι K => F B) (by ring)

theorem expo_neg_mul (κ : Series ι K) : expo (-κ) * expo κ = 1 := by
  rw [← expo_add, neg_add_cancel, expo_zero]

theorem expo_sum {α : Type*} (s : Finset α) (κ : α → Series ι K) :
    expo (∑ i ∈ s, κ i) = ∏ i ∈ s, expo (κ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expo_zero]
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, expo_add, ih]

theorem expo_congr {κ l : Series ι K} {B : Finset ι} (h : ∀ A ⊆ B, A.Nonempty → κ A = l A) :
    expo κ B = expo l B :=
  sum_congr rfl fun π _ => prod_congr rfl fun A hA =>
    h A (π.subset hA) (π.nonempty_of_mem_parts hA)

/-- The exponential determines its argument on nonempty sets. -/
theorem expo_injective {κ l : Series ι K} (h : expo κ = expo l) (B : Finset ι)
    (hB : B.Nonempty) : κ B = l B := by
  induction B using Finset.strongInduction with
  | H B ih =>
    obtain ⟨a, ha⟩ := hB
    have n := notMem_erase a B
    have e : (slot a κ * expo κ) (B.erase a) = (slot a l * expo l) (B.erase a) := by
      rw [← expo_insert _ n, ← expo_insert _ n, h]
    rw [Series.mul_apply, Series.mul_apply, ← h, ← sum_erase_add _ _ (mem_powerset_self _),
      ← sum_erase_add _ _ (mem_powerset_self (B.erase a))] at e
    rw [sum_congr rfl (g := fun S => slot a l S * expo κ (B.erase a \ S)) fun S hS => by
      have hS := mem_erase.1 hS
      have hs := mem_powerset.1 hS.2
      have na : a ∉ S := fun k => n (hs k)
      rw [slot_apply _ na, slot_apply _ na, ih _ (Finset.ssubset_iff_subset_ne.2
        ⟨insert_subset ha (hs.trans (erase_subset _ _)), fun k => hS.1 (by
          rw [← k, erase_insert na])⟩) (insert_nonempty a S)]] at e
    simpa [slot_apply _ n, insert_erase ha] using add_left_cancel e

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
end
