module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Entropy
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Positivity

/-! The ordered coupling of two weights on a finite chain by a common uniform
variable. The partial sums of the two weights are read at the same level. A move
by a large factor needs entropy, critical-state/work/moderate.md, section seven,
item 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling

open Finset

section Partial

variable {M : ℕ}

/-- The mass of the first `k` points. -/
def partialSum (p : Fin M → ℝ) (k : ℕ) : ℝ := ∑ i with i.val < k, p i

theorem partialSum_zero (p : Fin M → ℝ) : partialSum p 0 = 0 := by simp [partialSum]

theorem partialSum_succ (p : Fin M → ℝ) (i : Fin M) :
    partialSum p (i.val + 1) = partialSum p i.val + p i := by
  have h : (univ.filter fun j : Fin M => j.val < i.val + 1) =
      insert i (univ.filter fun j : Fin M => j.val < i.val) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [partialSum, h, sum_insert (by simp), add_comm]
  rfl

theorem partialSum_full (p : Fin M → ℝ) : partialSum p M = ∑ i, p i := by
  simp [partialSum]

theorem partialSum_mono {p : Fin M → ℝ} (hp : ∀ i, 0 < p i) : Monotone (partialSum p) := by
  intro k l h
  exact sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans_le h⟩)
    fun i _ _ => (hp i).le

theorem partialSum_one {k : ℕ} (hk : k ≤ M) : partialSum (fun _ : Fin M => 1) k = k := by
  induction k with
  | zero => simp [partialSum]
  | succ k ih => rw [partialSum_succ _ ⟨k,hk⟩, ih (by omega), Nat.cast_succ]

/-- The cell of a level. -/
theorem exists_cell {p : Fin M → ℝ} (h1 : ∑ i, p i = 1) {t : ℝ} (h0 : 0 < t) (ht : t ≤ 1) :
    ∃ i : Fin M, partialSum p i.val < t ∧ t ≤ partialSum p (i.val + 1) := by
  classical
  have hx : ∃ k, t ≤ partialSum p k := ⟨M, by rwa [partialSum_full, h1]⟩
  have hk := Nat.find_spec hx
  have hm : Nat.find hx ≤ M := Nat.find_min' hx (by rwa [partialSum_full, h1])
  have hz : Nat.find hx ≠ 0 := by
    intro h
    rw [h, partialSum_zero] at hk
    exact hk.not_gt h0
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hz
  rw [hn] at hk
  have hnM : n < M := by omega
  exact ⟨⟨n,hnM⟩, not_le.mp (Nat.find_min hx (show n < Nat.find hx by omega)), hk⟩

/-- A lower likelihood ratio gives larger partial sums. -/
theorem partialSum_le {p q : Fin M → ℝ} (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (hr : ∀ i j, i ≤ j → p j * q i ≤ p i * q j) (k : ℕ) : partialSum q k ≤ partialSum p k := by
  classical
  have hc (f : Fin M → ℝ) : partialSum f k + ∑ j with ¬ j.val < k, f j = ∑ j, f j :=
    sum_filter_add_sum_filter_not _ _ _
  have h : (∑ j with ¬ j.val < k, p j) * partialSum q k ≤
      partialSum p k * ∑ j with ¬ j.val < k, q j := by
    rw [partialSum, partialSum, sum_mul_sum, sum_mul_sum, sum_comm]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => hr i j ?_
    simp only [mem_filter, mem_univ, true_and] at hi hj
    exact Fin.le_def.mpr (by omega)
  have h1 := hc p
  have h2 := hc q
  rw [hp] at h1
  rw [hq] at h2
  rw [eq_sub_of_add_eq' h1, eq_sub_of_add_eq' h2] at h
  linarith

end Partial

section Step

open MeasureTheory

variable {M : ℕ}

/-- The step function of a level. -/
def step (p h : Fin M → ℝ) (t : ℝ) : ℝ :=
  ∑ i, (Set.Ioc (partialSum p i.val) (partialSum p (i.val + 1))).indicator (fun _ => h i) t

theorem step_eq {p : Fin M → ℝ} (hp : ∀ i, 0 < p i) (h : Fin M → ℝ) {t : ℝ} {i : Fin M}
    (h1 : partialSum p i.val < t) (h2 : t ≤ partialSum p (i.val + 1)) : step p h t = h i := by
  rw [step, Finset.sum_eq_single i, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨h1,h2⟩)]
  · intro j _ hj
    refine Set.indicator_of_notMem (fun ht => ?_) _
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hl | hl
    · exact (ht.2.trans (partialSum_mono hp (by omega : j.val + 1 ≤ i.val))).not_gt h1
    · exact (h2.trans (partialSum_mono hp (by omega : i.val + 1 ≤ j.val))).not_gt ht.1
  · simp

theorem integrable_step (p h : Fin M → ℝ) : Integrable (step p h) (volume.restrict (Set.Ioc 0 1)) :=
  integrable_finsetSum _ fun _ _ => (integrable_const _).indicator measurableSet_Ioc

theorem integral_step {p : Fin M → ℝ} (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (h : Fin M → ℝ) :
    ∫ t in Set.Ioc (0:ℝ) 1, step p h t = ∑ i, p i * h i := by
  have hs : (fun t => step p h t) = fun t => ∑ i, (Set.Ioc (partialSum p i.val)
      (partialSum p (i.val + 1))).indicator (fun _ => h i) t := rfl
  rw [hs, integral_finsetSum _ fun _ _ => (integrable_const _).indicator measurableSet_Ioc]
  refine sum_congr rfl fun i _ => ?_
  have hsub : Set.Ioc (partialSum p i.val) (partialSum p (i.val + 1)) ⊆ Set.Ioc 0 1 := by
    refine Set.Ioc_subset_Ioc ?_ ?_
    · rw [← partialSum_zero p]
      exact partialSum_mono hp (Nat.zero_le _)
    · rw [← h1, ← partialSum_full]
      exact partialSum_mono hp i.isLt
  rw [integral_indicator_const _ measurableSet_Ioc, measureReal_restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.mpr hsub, Real.volume_real_Ioc, partialSum_succ, add_sub_cancel_left,
    max_eq_left (hp i).le, smul_eq_mul]

/-- The comparison of two means by the common level. -/
theorem compare_level {p q : Fin M → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) (hr : ∀ i j, i ≤ j → p j * q i ≤ p i * q j)
    {Φ Ψ : Fin M → ℝ} {B : Fin M → Fin M → Prop} [∀ i j, Decidable (B i j)] {L c : ℝ}
    (hL : 0 ≤ L) (hc : 0 ≤ c) (h : ∀ i j, i ≤ j → Ψ j ≤ Φ i + if B i j then L else 0)
    (hb : ∀ i j t, B i j → partialSum p i.val < t → t ≤ partialSum p (i.val + 1) →
      partialSum q j.val < t → t ≤ partialSum q (j.val + 1) → 0 < t → t ≤ c) :
    ∑ j, q j * Ψ j ≤ ∑ i, p i * Φ i + L * c := by
  have hint : Integrable ((Set.Ioc 0 c).indicator fun _ => L) (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    (integrable_const _).indicator measurableSet_Ioc
  rw [← integral_step hq hq1, ← integral_step hp hp1]
  calc
    _ ≤ ∫ t in Set.Ioc (0:ℝ) 1, (step p Φ t + (Set.Ioc 0 c).indicator (fun _ => L) t) := by
      refine setIntegral_mono_on (integrable_step q Ψ) ((integrable_step p Φ).add hint)
        measurableSet_Ioc fun t ht => ?_
      obtain ⟨i,hi1,hi2⟩ := exists_cell hp1 ht.1 ht.2
      obtain ⟨j,hj1,hj2⟩ := exists_cell hq1 ht.1 ht.2
      have hij : i ≤ j := by
        by_contra hn
        have hl : j.val + 1 ≤ i.val := Fin.lt_def.mp (not_le.mp hn)
        exact ((hj2.trans (partialSum_le hp1 hq1 hr _)).trans (partialSum_mono hp hl)).not_gt hi1
      rw [step_eq hq Ψ hj1 hj2, step_eq hp Φ hi1 hi2]
      refine (h i j hij).trans (add_le_add_right ?_ _)
      split_ifs with hB
      · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht.1, hb i j t hB hi1 hi2 hj1 hj2 ht.1⟩)]
      · exact Set.indicator_nonneg (fun _ _ => hL) t
    _ ≤ _ := by
      rw [integral_add (integrable_step p Φ) hint]
      refine add_le_add_right ?_ _
      rw [integral_indicator_const _ measurableSet_Ioc,
        measureReal_restrict_apply measurableSet_Ioc, smul_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hL
      refine (measureReal_mono Set.inter_subset_left (by simp)).trans ?_
      rw [Real.volume_real_Ioc, sub_zero, max_eq_left hc]

end Step

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling
end
