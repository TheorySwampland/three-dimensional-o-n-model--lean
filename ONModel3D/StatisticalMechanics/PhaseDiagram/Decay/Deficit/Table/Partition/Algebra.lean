module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Act

/-! Families of tables, one for every block, form a ring with the exponential, and
their square norms obey the triangle inequality of that ring. The action of matrices in the
slots respects the operations. slow/stitch.md (9), (10). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

open Finset
open Series

namespace Family

variable {J V : Type} [DecidableEq J]

/-- The product over ordered splittings of the block. -/
def mul (K G : Family J V) : Family J V := fun A y => (K.at y * G.at y : Series J ℝ) A

/-- The exponential. -/
def exp (K : Family J V) : Family J V := fun A y => expo (K.at y) A

/-- The sum of two families. -/
def add (K G : Family J V) : Family J V := fun A y => K A y + G A y

/-- The square norms. -/
def mass [Fintype V] (K : Family J V) : Series J ℝ := fun A => size (K A)

theorem mass_nonneg [Fintype V] (K : Family J V) (A : Finset J) : 0 ≤ K.mass A := size_nonneg _

theorem at_apply {B S : Finset J} (K : Family J V) (x : {i // i ∈ B} → V) (h : S ⊆ B) :
    K.at x S = K S fun i => x ⟨i, h i.2⟩ := dite_eq_left h

theorem at_at {B A S : Finset J} (K : Family J V) (x : {i // i ∈ B} → V) (h : A ⊆ B)
    (hS : S ⊆ A) : K.at (fun i : {i // i ∈ A} => x ⟨i, h i.2⟩) S = K.at x S := by
  rw [at_apply K _ hS, at_apply K _ (hS.trans h)]

theorem exp_at {B A : Finset J} (K : Family J V) (x : {i // i ∈ B} → V) (h : A ⊆ B) :
    K.exp.at x A = expo (K.at x) A := by
  rw [at_apply _ _ h, exp]
  exact expo_congr fun S hS _ => K.at_at x h hS

theorem mul_at {B A : Finset J} (K G : Family J V) (x : {i // i ∈ B} → V) (h : A ⊆ B) :
    (K.mul G).at x A = (K.at x * G.at x) A := by
  rw [at_apply _ _ h, mul]
  exact Series.mul_congr (fun S hS => K.at_at x h hS) fun S hS => G.at_at x h hS

theorem exp_congr {K G : Family J V} (h : ∀ A : Finset J, A.Nonempty → K A = G A) :
    K.exp = G.exp := by
  ext B x
  refine expo_congr fun A hA n => ?_
  rw [at_apply _ _ hA, at_apply _ _ hA, h A n]

/-- The exponential of a sum. -/
theorem exp_add (K G : Family J V) : (K.add G).exp = K.exp.mul G.exp := by
  ext B x
  have e : (K.add G).at x = K.at x + G.at x := by
    ext A
    by_cases h : A ⊆ B
    · rw [Series.add_apply, at_apply _ _ h, at_apply _ _ h, at_apply _ _ h, add]
    · simp [Family.at, h]
  rw [exp, e, expo_add, mul]
  exact Series.mul_congr (fun S hS => (K.exp_at x hS).symm) fun S hS => (G.exp_at x hS).symm

/-- The slots of a block divided in two. -/
def cleave {S A : Finset J} (h : S ⊆ A) :
    (Σ b : Bool, {i // i ∈ if b then S else A \ S}) ≃ {i // i ∈ A} where
  toFun p := ⟨p.2.1, by
    rcases p with ⟨b, i, hi⟩
    cases b
    · exact sdiff_subset hi
    · exact h hi⟩
  invFun j := if k : j.1 ∈ S then ⟨true, j.1, k⟩ else ⟨false, j.1, mem_sdiff.2 ⟨j.2, k⟩⟩
  left_inv := by
    rintro ⟨b, j, hj⟩
    cases b
    · have : j ∉ S := (mem_sdiff.1 hj).2
      simp [this]
    · have : j ∈ S := hj
      simp [this]
  right_inv j := by
    refine Subtype.ext ?_
    by_cases k : j.1 ∈ S
    · exact congrArg (fun p : Σ b : Bool, {i // i ∈ if b then S else A \ S} => p.2.1)
        (dite_eq_left k)
    · exact congrArg (fun p : Σ b : Bool, {i // i ∈ if b then S else A \ S} => p.2.1)
        (dite_eq_right k)

variable [Fintype V]

theorem size_cleave {S A : Finset J} (h : S ⊆ A) (F : ({i // i ∈ S} → V) → ℝ)
    (G : ({i // i ∈ A \ S} → V) → ℝ) :
    size (fun x : {i // i ∈ A} → V => F (fun i => x ⟨i, h i.2⟩) *
      G fun i => x ⟨i, sdiff_subset i.2⟩) = size F * size G := by
  have := size_tensor (V := V) (cleave h) fun b => Bool.rec G F b
  simp only [Fintype.prod_bool] at this
  exact this

/-- The square norm of a product. -/
theorem mass_mul (K G : Family J V) (A : Finset J) :
    (K.mul G).mass A ≤ (K.mass * G.mass) A := by
  have e : (K.mul G) A = fun x => ∑ S ∈ A.powerset.attach,
      K S.1 (fun i => x ⟨i, mem_powerset.1 S.2 i.2⟩) * G (A \ S.1) fun i => x ⟨i, sdiff_subset i.2⟩ := by
    ext x
    rw [mul, Series.mul_apply, ← sum_attach]
    exact sum_congr rfl fun S _ => by
      rw [at_apply _ _ (mem_powerset.1 S.2), at_apply _ _ sdiff_subset]
  rw [mass, e, Series.mul_apply, ← sum_attach]
  refine (size_sum _ _).trans (le_of_eq (sum_congr rfl fun S _ => ?_))
  exact size_cleave (mem_powerset.1 S.2) (K S.1) (G (A \ S.1))

theorem mass_exp (K : Family J V) (A : Finset J) : K.exp.mass A ≤ expo K.mass A := K.size_expo A

/-- The square norm of the exponential with the block of one slot written apart. -/
theorem mass_exp_insert (K : Family J V) {a : J} {B : Finset J} (h : a ∉ B) :
    K.exp.mass (insert a B) ≤ (slot a K.mass * K.exp.mass) B := by
  have hs (S : Finset J) (hS : S ∈ B.powerset) : insert a S ⊆ insert a B :=
    insert_subset_insert a (mem_powerset.1 hS)
  have n (S : Finset J) (hS : S ∈ B.powerset) : a ∉ S := fun k => h (mem_powerset.1 hS k)
  have c (S : Finset J) : B \ S = insert a B \ insert a S := by
    rw [insert_sdiff_insert, sdiff_insert_of_notMem h]
  have e : K.exp (insert a B) = fun x => ∑ S ∈ B.powerset.attach,
      K (insert a S.1) (fun i => x ⟨i, hs S.1 S.2 i.2⟩) *
        K.exp (insert a B \ insert a S.1) fun i => x ⟨i, sdiff_subset i.2⟩ := by
    ext x
    rw [exp, expo_insert _ h, Series.mul_apply, ← sum_attach]
    refine sum_congr rfl fun S _ => ?_
    rw [slot_apply _ (n S.1 S.2), at_apply _ _ (hs S.1 S.2), c, ← K.exp_at x sdiff_subset,
      at_apply _ _ sdiff_subset]
  rw [mass, e, Series.mul_apply, ← sum_attach]
  refine (size_sum _ _).trans (le_of_eq (sum_congr rfl fun S _ => ?_))
  rw [slot_apply _ (n S.1 S.2), c]
  exact size_cleave (hs S.1 S.2) (K (insert a S.1)) (K.exp (insert a B \ insert a S.1))

/-- The action respects products. -/
theorem act_mul (M : J → V → V → ℝ) (K G : Family J V) :
    (K.mul G).act M = (K.act M).mul (G.act M) := by
  ext A x
  have e : (K.mul G) A = fun x => ∑ S ∈ A.powerset.attach,
      K S.1 (fun i => x ⟨i, mem_powerset.1 S.2 i.2⟩) * G (A \ S.1) fun i => x ⟨i, sdiff_subset i.2⟩ := by
    ext x
    rw [mul, Series.mul_apply, ← sum_attach]
    exact sum_congr rfl fun S _ => by
      rw [at_apply _ _ (mem_powerset.1 S.2), at_apply _ _ sdiff_subset]
  rw [Family.act, e, act_sum, mul, Series.mul_apply]
  refine .trans (sum_congr rfl fun S _ => ?_) (sum_attach A.powerset fun S =>
    (K.act M).at x S * (G.act M).at x (A \ S))
  have k := act_tensor (V := V) (cleave (mem_powerset.1 S.2)) (fun i => M i)
    (fun b => Bool.rec (G (A \ S.1)) (K S.1) b) x
  simp only [Fintype.prod_bool] at k
  rw [at_apply _ _ (mem_powerset.1 S.2), at_apply _ _ sdiff_subset]
  exact k

theorem act_exp (M : J → V → V → ℝ) (K : Family J V) : K.exp.act M = (K.act M).exp := by
  ext A x
  exact K.act_expo M x

end Family

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
end
