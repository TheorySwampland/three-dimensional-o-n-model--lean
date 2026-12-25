module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Base.Report
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Field

/-! Weighted finite trees of reports: sums over the records with a common beginning,
and martingale differences for a nonnegative weight. The weight need not be normalized
and may vanish. The tree part of non-gaussianity/positive/change.md (1), (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open Finset

variable {K k l : ℕ} {A E : Type} {ξ ξ' ξ'' : Record K}

theorem Same.refl (k : ℕ) (ξ : Record K) : Same k ξ ξ := fun _ _ => rfl

theorem Same.symm (h : Same k ξ ξ') : Same k ξ' ξ := fun l hl => (h l hl).symm

theorem Same.trans (h : Same k ξ ξ') (h' : Same k ξ' ξ'') : Same k ξ ξ'' :=
  fun l hl => (h l hl).trans (h' l hl)

theorem Same.mono (hkl : k ≤ l) (h : Same l ξ ξ') : Same k ξ ξ' :=
  fun i hi => h i (hi.trans_le hkl)

theorem same_comm : Same k ξ ξ' ↔ Same k ξ' ξ := ⟨Same.symm, Same.symm⟩

theorem same_zero (ξ ξ' : Record K) : Same 0 ξ ξ' := fun _ h => absurd h (Nat.not_lt_zero _)

theorem same_top (h : Same K ξ ξ') : ξ = ξ' := funext fun i => h i i.isLt

theorem Known.mono {X : Record K → A} (hkl : k ≤ l) (h : Known k X) : Known l X :=
  fun ξ ξ' hs => h ξ ξ' (hs.mono hkl)

theorem known_top (X : Record K → A) : Known K X := fun _ _ h => congrArg X (same_top h)

theorem known_const (a : A) : Known k fun _ : Record K => a := fun _ _ _ => rfl

theorem known_sign {i : Fin K} (h : i.val < k) : Known k fun ξ : Record K => sign (ξ i) :=
  fun _ _ hs => congrArg sign (hs i h)

theorem Known.comp {B : Type} {X : Record K → A} (h : Known k X) (f : A → B) :
    Known k fun ξ => f (X ξ) := fun ξ ξ' hs => congrArg f (h ξ ξ' hs)

theorem Known.comp₂ {B C : Type} {X : Record K → A} {Y : Record K → B} (hX : Known k X)
    (hY : Known k Y) (f : A → B → C) : Known k fun ξ => f (X ξ) (Y ξ) :=
  fun ξ ξ' hs => congrArg₂ f (hX ξ ξ' hs) (hY ξ ξ' hs)

theorem Known.sum {ι : Type} [AddCommMonoid A] {s : Finset ι} {X : ι → Record K → A}
    (h : ∀ i ∈ s, Known k (X i)) : Known k fun ξ => ∑ i ∈ s, X i ξ :=
  fun ξ ξ' hs => Finset.sum_congr rfl fun i hi => h i hi ξ ξ' hs

theorem sign_mul_self (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]

theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> norm_num [sign]

theorem sign_eq (b : Bool) : sign b = 1 ∨ sign b = -1 := by cases b <;> norm_num [sign]

open scoped Classical in
/-- The records which agree with `ξ` on the first `k` reports. -/
def block (k : ℕ) (ξ : Record K) : Finset (Record K) := {ξ' | Same k ξ ξ'}

@[simp] theorem mem_block : ξ' ∈ block k ξ ↔ Same k ξ ξ' := by simp [block]

theorem self_mem_block : ξ ∈ block k ξ := mem_block.mpr (Same.refl k ξ)

theorem block_congr (h : Same k ξ ξ') : block k ξ = block k ξ' := by
  ext ξ''
  simp only [mem_block]
  exact ⟨h.symm.trans, h.trans⟩

theorem block_zero (ξ : Record K) : block 0 ξ = univ := by
  ext ξ'
  simp [same_zero]

theorem block_top (ξ : Record K) : block K ξ = {ξ} := by
  ext ξ'
  simp only [mem_block, mem_singleton]
  exact ⟨fun h => (same_top h).symm, fun h => h ▸ Same.refl K ξ⟩

theorem card_block_pos : 0 < #(block k ξ) := card_pos.mpr ⟨ξ, self_mem_block⟩

/-- A sum over the block is known at its level. -/
theorem known_block [AddCommMonoid A] (f : Record K → A) :
    Known k fun ξ => ∑ ξ' ∈ block k ξ, f ξ' := fun _ _ h => by
  simp only [block_congr h]

/-- A sum over all records is an average of the sums over the blocks. -/
theorem sum_block (k : ℕ) (f : Record K → ℝ) :
    ∑ ξ, (#(block k ξ) : ℝ)⁻¹ * ∑ ξ' ∈ block k ξ, f ξ' = ∑ ξ, f ξ := by
  have h1 (ξ : Record K) : (#(block k ξ) : ℝ)⁻¹ * ∑ ξ' ∈ block k ξ, f ξ' =
      ∑ ξ', if ξ' ∈ block k ξ then (#(block k ξ') : ℝ)⁻¹ * f ξ' else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun ξ' h => by rw [block_congr (mem_block.mp h)]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ' _ => ?_
  have h2 (ξ : Record K) : (ξ' ∈ block k ξ) ↔ ξ ∈ block k ξ' := by
    simp only [mem_block, same_comm]
  simp only [h2]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast card_block_pos.ne'), one_mul]

theorem sum_le_of_block {f g : Record K → ℝ}
    (h : ∀ ξ, ∑ ξ' ∈ block k ξ, f ξ' ≤ ∑ ξ' ∈ block k ξ, g ξ') : ∑ ξ, f ξ ≤ ∑ ξ, g ξ := by
  rw [← sum_block k f, ← sum_block k g]
  exact Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (h ξ) (by positivity)

theorem sum_eq_of_block {f g : Record K → ℝ}
    (h : ∀ ξ, ∑ ξ' ∈ block k ξ, f ξ' = ∑ ξ' ∈ block k ξ, g ξ') : ∑ ξ, f ξ = ∑ ξ, g ξ :=
  le_antisymm (sum_le_of_block (k := k) fun ξ => (h ξ).le)
    (sum_le_of_block (k := k) fun ξ => (h ξ).ge)

/-- A finer block refines the sum over a coarser one. -/
theorem block_le_of_block (hkl : k ≤ l) {f g : Record K → ℝ}
    (h : ∀ ξ, ∑ ξ' ∈ block l ξ, f ξ' ≤ ∑ ξ' ∈ block l ξ, g ξ') (ξ : Record K) :
    ∑ ξ' ∈ block k ξ, f ξ' ≤ ∑ ξ' ∈ block k ξ, g ξ' := by
  have h1 (f : Record K → ℝ) : ∑ ξ' ∈ block k ξ, f ξ' =
      ∑ ξ', if ξ' ∈ block k ξ then f ξ' else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [h1, h1]
  refine sum_le_of_block (k := l) fun η => ?_
  have h2 (f : Record K → ℝ) : (∑ ξ' ∈ block l η, if ξ' ∈ block k ξ then f ξ' else 0) =
      if η ∈ block k ξ then ∑ ξ' ∈ block l η, f ξ' else 0 := by
    have h3 : ∀ ξ' ∈ block l η, (ξ' ∈ block k ξ ↔ η ∈ block k ξ) := fun ξ' h' => by
      have h4 := (mem_block.mp h').mono hkl
      simp only [mem_block]
      exact ⟨fun h => h.trans h4.symm, fun h => h.trans h4⟩
    split_ifs with h5
    · exact Finset.sum_congr rfl fun ξ' h' => ite_eq_left ((h3 ξ' h').mpr h5)
    · exact Finset.sum_eq_zero fun ξ' h' => ite_eq_right fun h => h5 ((h3 ξ' h').mp h)
  rw [h2, h2]
  split_ifs
  · exact h η
  · exact le_rfl

/-- A known sign times the next report has the sum zero on every block. -/
theorem sum_sign {i : Fin K} (hk : k ≤ i.val) {X : Record K → ℝ} (hX : Known i.val X)
    (ξ : Record K) : ∑ ξ' ∈ block k ξ, X ξ' * sign (ξ' i) = 0 := by
  have hs (η : Record K) : Same i.val η (Function.update η i (!η i)) := fun l hl => by
    rw [Function.update_of_ne (fun h => (h ▸ hl).ne rfl)]
  refine Finset.sum_involution (fun η _ => Function.update η i (!η i)) (fun η _ => ?_)
    (fun η _ _ h => ?_) (fun η h => ?_) fun η _ => ?_
  · rw [← hX _ _ (hs η), Function.update_self, sign_not]
    ring
  · have h1 := congrFun h i
    rw [Function.update_self] at h1
    cases h2 : η i <;> simp [h2] at h1
  · exact mem_block.mpr ((mem_block.mp h).trans ((hs η).mono hk))
  · simp

/-- Differences of a martingale on the tree with the weight `w`. -/
structure Difference [NormedAddCommGroup E] [NormedSpace ℝ E] (w : Record K → ℝ)
    (d : Fin K → Record K → E) : Prop where
  known : ∀ i : Fin K, Known (i.val + 1) (d i)
  centred : ∀ (i : Fin K) ξ, ∑ ξ' ∈ block i.val ξ, w ξ' • d i ξ' = 0

/-- The martingale after the first `k` reports. -/
def partialSum [AddCommMonoid E] (d : Fin K → Record K → E) (k : ℕ) (ξ : Record K) : E :=
  ∑ i : Fin K with i.val < k, d i ξ

section Sum

variable [AddCommMonoid E] (d : Fin K → Record K → E)

theorem partialSum_zero : partialSum d 0 ξ = 0 := by simp [partialSum]

theorem partialSum_top : partialSum d K ξ = ∑ i, d i ξ := by simp [partialSum]

theorem partialSum_step (h : k < K) :
    partialSum d (k+1) ξ = partialSum d k ξ + d ⟨k, h⟩ ξ := by
  have h1 : (univ.filter fun i : Fin K => i.val < k+1) =
      insert ⟨k, h⟩ (univ.filter fun i : Fin K => i.val < k) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [partialSum, h1, Finset.sum_insert (by simp), add_comm]
  rfl

theorem partialSum_succ (i : Fin K) (ξ : Record K) :
    partialSum d (i.val + 1) ξ = partialSum d i.val ξ + d i ξ := partialSum_step d i.isLt

variable {d}

theorem known_partialSum (h : ∀ i : Fin K, i.val < k → Known k (d i)) :
    Known k (partialSum d k) := Known.sum fun i hi => h i (mem_filter.mp hi).2

theorem adapted_partialSum (h : ∀ i : Fin K, Known (i.val+1) (d i)) :
    Known k (partialSum d k) := known_partialSum fun i hi => (h i).mono hi

end Sum

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
