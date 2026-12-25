module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Wick

/-! Tables on fewer slots. The operations on functions of finite sets commute with
injections of the slots, so the value of a table on a block is the table of the
same kind with the block as its slots, and all tables are symmetric. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

open Finset
open Series
open Tensor (corrected cumulant removal joint appell third)

variable {ι κ K : Type*} [DecidableEq ι] [DecidableEq κ] [CommRing K]

/-- The pull back along an injection of slots. -/
def pull (φ : κ ↪ ι) (F : Series ι K) : Series κ K := fun B => F (B.map φ)

theorem pull_mul (φ : κ ↪ ι) (F G : Series ι K) : pull φ (F * G) = pull φ F * pull φ G := by
  ext B
  rw [pull, Series.mul_apply, Series.mul_apply]
  refine (sum_bij (fun S _ => S.map φ) ?_ ?_ ?_ ?_).symm
  · intro S hS; exact mem_powerset.2 (map_subset_map.2 (mem_powerset.1 hS))
  · intro S _ T _ h; exact map_injective φ h
  · intro S hS
    obtain ⟨T, hT, rfl⟩ := subset_map_iff.1 (mem_powerset.1 hS)
    exact ⟨T, mem_powerset.2 hT, rfl⟩
  · intro S _; rw [pull, pull, map_sdiff]

omit [DecidableEq ι] [DecidableEq κ] in
theorem pull_neg (φ : κ ↪ ι) (F : Series ι K) : pull φ (-F) = -pull φ F := rfl
theorem pull_sub (φ : κ ↪ ι) (F G : Series ι K) : pull φ (F - G) = pull φ F - pull φ G := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; rfl

theorem pull_expo (φ : κ ↪ ι) (k : Series ι K) : pull φ (expo k) = expo (pull φ k) := by
  refine eq_expo (by simp [pull]) fun a B h => ?_
  have h' : φ a ∉ B.map φ := by simpa using h
  have e := congrFun (pull_mul φ (slot (φ a) k) (expo k)) B
  rw [pull, map_insert, expo_insert k h']
  refine e.trans (Series.mul_congr (fun S hS => ?_) fun _ _ => rfl)
  have n : a ∉ S := fun k => h (hS k)
  have n' : φ a ∉ S.map φ := by simpa using n
  rw [slot_apply _ n, pull, pull, slot_apply _ n', map_insert]

theorem pull_loga (φ : κ ↪ ι) (m : Series ι K) {B : Finset κ} (hB : B.Nonempty) :
    pull φ (loga m) B = loga (pull φ m) B := by
  refine expo_injective ?_ B hB
  rw [← pull_expo, expo_loga, expo_loga]
  ext S
  simp only [pull, unital, map_eq_empty]

variable {Ω V J I : Type} [DecidableEq J] [DecidableEq I]

omit [DecidableEq J] [DecidableEq I] in
theorem pull_power (φ : I ↪ J) (t : J → ℝ) : pull φ (power t) = power (t ∘ φ) := by
  ext B; exact prod_map B φ t

theorem pull_wick (φ : I ↪ J) (k : Series J ℝ) (t : J → ℝ) :
    pull φ (wick k t) = wick (pull φ k) (t ∘ φ) := by
  rw [wick, pull_mul, pull_power, pull_expo, pull_neg, wick]

theorem cumulant_map (E : (Ω → ℝ) → ℝ) (φ : I ↪ J) (f : J → Ω → ℝ) {B : Finset I}
    (hB : B.Nonempty) : cumulant E f (B.map φ) = cumulant E (f ∘ φ) B := by
  refine (pull_loga φ (moment E f) hB).trans ?_
  congr 1
  ext S
  simp [pull, moment]

/-- The slots in a block. -/
def block (B : Finset J) : {i // i ∈ B} ↪ J := Function.Embedding.subtype _

omit [DecidableEq J] in
theorem map_block (B : Finset J) : (univ : Finset {i // i ∈ B}).map (block B) = B := by
  ext i; simp [block]

/-- A cumulant of a block is the table of cumulants at the sites of the block. -/
theorem cumulant_block (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (x : J → V) {B : Finset J}
    (hB : B.Nonempty) :
    cumulant E (fun i => Q (x i)) B = joint E Q fun i : {i // i ∈ B} => x i := by
  conv_lhs => rw [← map_block B]
  refine cumulant_map E (block B) _ ?_
  obtain ⟨i, hi⟩ := hB
  exact ⟨⟨i, hi⟩, mem_univ _⟩

/-- A corrected product on a block. -/
theorem wick_block (k : Series J ℝ) (t : J → ℝ) (B : Finset J) :
    wick k t B = wick (pull (block B) k) (fun i : {i // i ∈ B} => t i) univ := by
  conv_lhs => rw [← map_block B]
  exact congrFun (pull_wick (block B) k t) univ

theorem wick_congr {k l : Series J ℝ} (t : J → ℝ) {B : Finset J}
    (h : ∀ A ⊆ B, A.Nonempty → k A = l A) : wick k t B = wick l t B :=
  Series.mul_congr (fun _ _ => rfl) fun S hS => expo_congr fun A hA n => by
    rw [Series.neg_apply, Series.neg_apply, h A (hA.trans hS) n]

/-- The Appell table on a block. -/
theorem appell_block (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (x : J → V) (B : Finset J) (ω : Ω) :
    wick (cumul E fun i => Q (x i)) (fun i => Q (x i) ω) B =
      appell E Q (fun i : {i // i ∈ B} => x i) ω := by
  rw [wick_block, appell, corrected_eq]
  exact wick_congr _ fun A _ n => cumulant_map E (block B) (fun i => Q (x i)) n

/-- The coefficients up to the third order. -/
def low (k : Series J ℝ) : Series J ℝ := cut (fun A => #A ≤ 3) k

/-- The table with the cumulants up to the third order removed, on a block. -/
theorem third_block (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (x : J → V) (B : Finset J) (ω : Ω) :
    wick (low (cumul E fun i => Q (x i))) (fun i => Q (x i) ω) B =
      third E Q (fun i : {i // i ∈ B} => x i) ω := by
  rw [wick_block, third, corrected_eq]
  refine wick_congr _ fun A _ n => ?_
  simp only [pull, low, cut, card_map]
  split_ifs
  · exact cumulant_map E (block B) (fun i => Q (x i)) n
  · rfl

variable [Fintype I] [Fintype J]

/-- The tables are symmetric, also under a change of the names of the slots. -/
theorem joint_equiv [Nonempty I] (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (e : I ≃ J) (x : J → V) :
    joint E Q (x ∘ e) = joint E Q x := by
  rw [joint, joint, ← map_univ_equiv e]
  exact (cumulant_map E e.toEmbedding (fun i => Q (x i)) univ_nonempty).symm

theorem appell_equiv (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (e : I ≃ J) (x : J → V) (ω : Ω) :
    appell E Q (x ∘ e) ω = appell E Q x ω := by
  rw [appell, appell, corrected_eq, corrected_eq, ← map_univ_equiv e]
  refine .trans ?_ (congrArg (fun F : Series I ℝ => F univ) (pull_wick e.toEmbedding _ _)).symm
  exact wick_congr _ fun A _ n => (cumulant_map E e.toEmbedding (fun i => Q (x i)) n).symm

theorem third_equiv (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (e : I ≃ J) (x : J → V) (ω : Ω) :
    third E Q (x ∘ e) ω = third E Q x ω := by
  rw [third, third, corrected_eq, corrected_eq, ← map_univ_equiv e]
  refine .trans ?_ (congrArg (fun F : Series I ℝ => F univ) (pull_wick e.toEmbedding _ _)).symm
  refine wick_congr _ fun A _ n => ?_
  simp only [pull, card_map]
  split_ifs
  · exact (cumulant_map E e.toEmbedding (fun i => Q (x i)) n).symm
  · rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
end
