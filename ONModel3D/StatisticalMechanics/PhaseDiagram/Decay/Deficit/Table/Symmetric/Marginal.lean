module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Logic.Function.Basic

/-! Partial sums of a function of finitely many indices and the inequality of
Finner type for factors which share every index in pairs, used in
non-gaussianity/slow/stitch.md (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric

open Finset

variable {P Q K V : Type} [Fintype P] [DecidableEq P] [Fintype V] [DecidableEq V]

/-- The sum over the indices in `D`, the others being fixed by `x`. -/
def sumOver (D : Finset P) (f : (P → V) → ℝ) (x : P → V) : ℝ :=
  ∑ y : P → V with ∀ p, p ∉ D → y p = x p, f y

/-- A function which uses the indices in `L` only. -/
def Uses (L : Finset P) (f : (P → V) → ℝ) : Prop :=
  ∀ x y, (∀ p ∈ L, x p = y p) → f x = f y

theorem sumOver_univ (f : (P → V) → ℝ) (x : P → V) : sumOver univ f x = ∑ y, f y := by
  simp [sumOver]

theorem sumOver_empty (f : (P → V) → ℝ) (x : P → V) : sumOver ∅ f x = f x := by
  have : (univ.filter fun y : P → V => ∀ p, p ∉ (∅ : Finset P) → y p = x p) = {x} := by
    ext y; simp [funext_iff]
  rw [sumOver, this, sum_singleton]

theorem sumOver_nonneg {D : Finset P} {f : (P → V) → ℝ} (h : ∀ x, 0 ≤ f x) (x : P → V) :
    0 ≤ sumOver D f x := sum_nonneg fun y _ => h y

theorem sumOver_mono {D : Finset P} {f g : (P → V) → ℝ} (h : ∀ x, f x ≤ g x) (x : P → V) :
    sumOver D f x ≤ sumOver D g x := sum_le_sum fun y _ => h y

theorem abs_sumOver_le (D : Finset P) (f : (P → V) → ℝ) (x : P → V) :
    |sumOver D f x| ≤ sumOver D (fun y => |f y|) x := abs_sum_le_sum_abs _ _

theorem sumOver_insert {D : Finset P} {p : P} (hp : p ∉ D) (f : (P → V) → ℝ) (x : P → V) :
    sumOver (insert p D) f x = ∑ v, sumOver D f (Function.update x p v) := by
  classical
  unfold sumOver
  rw [← sum_fiberwise (univ.filter fun y : P → V => ∀ q, q ∉ insert p D → y q = x q) (fun y => y p)]
  refine sum_congr rfl fun v _ => sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_insert, not_or]
  constructor
  · rintro ⟨h, rfl⟩ q hq
    by_cases e : q = p
    · subst e; simp
    · simpa [e] using h q ⟨e, hq⟩
  · intro h
    refine ⟨fun q hq => by simpa [hq.1] using h q hq.2, by simpa using h p hp⟩

theorem sumOver_union {D E : Finset P} (h : Disjoint D E) (f : (P → V) → ℝ) (x : P → V) :
    sumOver (D ∪ E) f x = sumOver D (sumOver E f) x := by
  induction D using Finset.induction_on generalizing x with
  | empty => simp [sumOver_empty]
  | insert p D hp ih =>
    rw [disjoint_insert_left] at h
    rw [insert_union, sumOver_insert (by simp [hp, h.1]), sumOver_insert hp]
    exact sum_congr rfl fun v _ => ih h.2 _

theorem Uses.sumOver {L D : Finset P} {f : (P → V) → ℝ} (h : Uses L f) :
    Uses L (sumOver D f) := by
  induction D using Finset.induction_on with
  | empty => intro x y e; simpa [sumOver_empty] using h x y e
  | insert p D hp ih =>
    intro x y e
    rw [sumOver_insert hp, sumOver_insert hp]
    refine sum_congr rfl fun v _ => ih _ _ fun q hq => ?_
    by_cases c : q = p
    · subst c; simp
    · simpa [c] using e q hq

omit [Fintype P] [Fintype V] [DecidableEq V] in
theorem Uses.update {L : Finset P} {f : (P → V) → ℝ} (h : Uses L f) {p : P} (hp : p ∉ L)
    (x : P → V) (v : V) : f (Function.update x p v) = f x :=
  h _ _ fun q hq => Function.update_of_ne (by rintro rfl; exact hp hq) _ _

/-- The sum over the image of an injective map. -/
theorem sumOver_image [Fintype Q] [DecidableEq Q] {e : Q → P} (he : Function.Injective e)
    (f : (P → V) → ℝ) (x : P → V) :
    sumOver (univ.image e) f x = ∑ t : Q → V, f (Function.extend e t x) := by
  symm
  refine sum_bij' (fun t _ => Function.extend e t x) (fun y _ => y ∘ e) ?_ ?_ ?_ ?_ ?_
  · intro t _
    simp only [mem_filter, mem_univ, true_and, mem_image, not_exists]
    intro p hp
    exact Function.extend_apply' _ _ _ (by simpa using hp)
  · intros; simp
  · intro t _; ext q; simp [he.extend_apply]
  · intro y hy
    simp only [mem_filter, mem_univ, true_and, mem_image, not_exists] at hy
    ext p
    by_cases c : ∃ q, e q = p
    · obtain ⟨q, rfl⟩ := c; simp [he.extend_apply]
    · rw [Function.extend_apply' _ _ _ c]; exact (hy p (by simpa using c)).symm
  · intros; rfl

variable [Fintype K] [DecidableEq K]

/-- Indices which belong to one factor each are summed factor by factor. -/
theorem sumOver_prod {L : K → Finset P} {f : K → (P → V) → ℝ} (h : ∀ k, Uses (L k) (f k))
    (D : Finset P) (one : ∀ p ∈ D, ∃ k, ∀ j, p ∈ L j ↔ j = k) (x : P → V) :
    sumOver D (fun y => ∏ k, f k y) x = ∏ k, sumOver (D ∩ L k) (f k) x := by
  induction D using Finset.induction_on generalizing x with
  | empty => simp [sumOver_empty]
  | insert p D hp ih =>
    rw [sumOver_insert hp]
    simp_rw [ih fun q hq => one q (mem_insert_of_mem hq)]
    obtain ⟨k, hk⟩ := one p (mem_insert_self _ _)
    rw [← mul_prod_erase univ _ (mem_univ k), insert_inter_of_mem ((hk k).2 rfl),
      sumOver_insert (by simp [hp]), sum_mul]
    refine sum_congr rfl fun v _ => ?_
    rw [← mul_prod_erase univ _ (mem_univ k)]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    have hj' : p ∉ L j := fun c => (mem_erase.1 hj).1 ((hk j).1 c)
    rw [insert_inter_of_notMem hj', (h j).sumOver.update hj']

/-- Indices which belong to two factors each are summed by the Cauchy inequality. -/
theorem sumOver_prod_le {L : K → Finset P} {f : K → (P → V) → ℝ} (h : ∀ k, Uses (L k) (f k))
    (pos : ∀ k x, 0 ≤ f k x) (D : Finset P)
    (two : ∀ p ∈ D, ∃ k k', k ≠ k' ∧ ∀ j, p ∈ L j ↔ j = k ∨ j = k') (x : P → V) :
    sumOver D (fun y => ∏ k, f k y) x ≤
      ∏ k, Real.sqrt (sumOver (D ∩ L k) (fun y => f k y ^ 2) x) := by
  have use (k) : Uses (L k) fun y => f k y ^ 2 := fun x y e => congrArg (· ^ 2) (h k x y e)
  induction D using Finset.induction_on generalizing x with
  | empty => simp [sumOver_empty, Real.sqrt_sq (pos _ _)]
  | insert p D hp ih =>
    rw [sumOver_insert hp]
    refine (sum_le_sum fun v _ => ih (fun q hq => two q (mem_insert_of_mem hq)) _).trans ?_
    obtain ⟨k, k', ne, hk⟩ := two p (mem_insert_self _ _)
    have mem : k' ∈ univ.erase k := by simp [ne.symm]
    simp_rw [← mul_prod_erase univ _ (mem_univ k), ← mul_prod_erase _ _ mem]
    rw [insert_inter_of_mem ((hk k).2 (.inl rfl)), insert_inter_of_mem ((hk k').2 (.inr rfl)),
      sumOver_insert (by simp [hp]), sumOver_insert (by simp [hp])]
    have rest (v : V) : ∏ j ∈ (univ.erase k).erase k', Real.sqrt (sumOver (D ∩ L j)
        (fun y => f j y ^ 2) (Function.update x p v)) = ∏ j ∈ (univ.erase k).erase k',
        Real.sqrt (sumOver (insert p D ∩ L j) (fun y => f j y ^ 2) x) := by
      refine prod_congr rfl fun j hj => ?_
      simp only [mem_erase, mem_univ, and_true] at hj
      have hj' : p ∉ L j := fun c => by rcases (hk j).1 c with c | c <;> simp_all
      rw [insert_inter_of_notMem hj', (use j).sumOver.update hj']
    simp_rw [rest, ← mul_assoc]
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => Real.sqrt_nonneg _)
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
    congr 2 <;> refine sum_congr rfl fun v _ => Real.sq_sqrt (sumOver_nonneg (fun _ => sq_nonneg _) _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric
end
