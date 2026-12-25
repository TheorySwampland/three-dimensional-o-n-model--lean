module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Averages over dyadic scales weighted by a divergent bounded sequence of
deficits, summable/average.md. An average is a linear functional on all
sequences, positive and shift invariant on the bounded sequences whose partial
sums are controlled by the deficits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open Filter Finset
open scoped Topology

variable {d s t a b : ℕ → ℝ}

/-- A bounded sequence whose absolute partial sums are controlled by those of `d`. -/
def Mild (d s : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, (∀ k, |s k| ≤ C) ∧ ∀ᶠ n in atTop, ∑ k ∈ range n, |s k| ≤ C * ∑ k ∈ range n, d k

/-- A divergent nonnegative bounded sequence. -/
structure Divergent (d : ℕ → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ d k
  bounded : ∃ C, ∀ k, d k ≤ C
  diverges : Tendsto (fun n => ∑ k ∈ range n, d k) atTop atTop

theorem Divergent.of_not_summable (hd : ∀ k, 0 ≤ d k) (hb : ∃ C, ∀ k, d k ≤ C)
    (hs : ¬ Summable d) : Divergent d :=
  ⟨hd,hb,(not_summable_iff_tendsto_nat_atTop_of_nonneg hd).mp hs⟩

/-- An average with the weights `d`. -/
structure IsAverage (d : ℕ → ℝ) (Λ : (ℕ → ℝ) →ₗ[ℝ] ℝ) : Prop where
  nonneg : ∀ s, Mild d s → (∀ᶠ k in atTop, 0 ≤ s k) → 0 ≤ Λ s
  norm : Λ d = 1
  shift : ∀ s, Mild d s → Λ (fun k => s (k+1)) = Λ s
  summable : ∀ s, Summable (fun k => |s k|) → Λ s = 0

namespace Mild

theorem mono (ht : Mild d t) (h : ∀ k, |s k| ≤ |t k|) : Mild d s := by
  obtain ⟨C,h1,h2⟩ := ht
  exact ⟨C,fun k => (h k).trans (h1 k),h2.mono fun n hn =>
    (sum_le_sum fun k _ => h k).trans hn⟩

theorem self (hd : Divergent d) : Mild d d := by
  obtain ⟨C,hC⟩ := hd.bounded
  refine ⟨max C 1,fun k => ?_,.of_forall fun n => ?_⟩
  · rw [abs_of_nonneg (hd.nonneg k)]
    exact (hC k).trans (le_max_left _ _)
  · simp only [abs_of_nonneg (hd.nonneg _)]
    exact le_mul_of_one_le_left (sum_nonneg fun k _ => hd.nonneg k) (le_max_right _ _)

theorem add (hs : Mild d s) (ht : Mild d t) : Mild d (s + t) := by
  obtain ⟨C,h1,h2⟩ := hs
  obtain ⟨D,h3,h4⟩ := ht
  refine ⟨C+D,fun k => (abs_add_le _ _).trans (add_le_add (h1 k) (h3 k)),?_⟩
  filter_upwards [h2,h4] with n hn hm
  rw [add_mul]
  refine (sum_le_sum fun k _ => abs_add_le (s k) (t k)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add hn hm

theorem smul (c : ℝ) (hs : Mild d s) : Mild d (c • s) := by
  obtain ⟨C,h1,h2⟩ := hs
  refine ⟨|c| * C,fun k => ?_,h2.mono fun n hn => ?_⟩
  · rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (h1 k) (abs_nonneg c)
  · simp only [Pi.smul_apply,smul_eq_mul,abs_mul]
    rw [← mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left hn (abs_nonneg c)

theorem of_summable (hd : Divergent d) (hs : Summable fun k => |s k|) : Mild d s := by
  have hn : 0 ≤ ∑' k, |s k| := tsum_nonneg fun k => abs_nonneg _
  refine ⟨∑' k, |s k|,fun k => hs.le_tsum k fun _ _ => abs_nonneg _,?_⟩
  filter_upwards [hd.diverges.eventually_ge_atTop 1] with n h
  exact (hs.sum_le_tsum _ fun _ _ => abs_nonneg _).trans (le_mul_of_one_le_right hn h)

/-- Any bounded perturbation of the partial sums is allowed. -/
theorem of_sum_le (hd : Divergent d) {C B : ℝ} (h1 : ∀ k, |s k| ≤ C)
    (h2 : ∀ n, ∑ k ∈ range n, |s k| ≤ C * ∑ k ∈ range n, d k + B) : Mild d s := by
  refine ⟨C + |B|,fun k => (h1 k).trans (le_add_of_nonneg_right (abs_nonneg B)),?_⟩
  filter_upwards [hd.diverges.eventually_ge_atTop 1] with n h
  have := mul_le_mul_of_nonneg_left h (abs_nonneg B)
  rw [mul_one] at this
  linarith [h2 n,le_abs_self B]

theorem later (hd : Divergent d) (hs : Mild d s) : Mild d fun k => s (k+1) := by
  obtain ⟨C,h1,h2⟩ := hs
  have hC : 0 ≤ C := (abs_nonneg _).trans (h1 0)
  refine ⟨2*C,fun k => (h1 (k+1)).trans (by linarith),?_⟩
  filter_upwards [h2,hd.diverges.eventually_ge_atTop 1] with n h h'
  have h3 := sum_range_succ' (fun k => |s k|) n
  rw [sum_range_succ] at h3
  have := mul_le_mul_of_nonneg_left h' hC
  linarith [h1 n,abs_nonneg (s 0)]

theorem laterN (hd : Divergent d) (hs : Mild d s) (m : ℕ) : Mild d fun k => s (k+m) := by
  induction m with
  | zero => exact hs
  | succ m ih => exact (ih.later hd).mono fun k => by rw [add_right_comm,add_assoc]

theorem earlier (hd : Divergent d) (hs : Mild d s) (m : ℕ) : Mild d fun k => s (k-m) := by
  obtain ⟨C,h1,h2⟩ := hs
  have hC : 0 ≤ C := (abs_nonneg _).trans (h1 0)
  have h3 (n : ℕ) : ∑ k ∈ range n, |s (k-m)| ≤ ∑ k ∈ range n, |s k| + m * C := by
    induction n with
    | zero => simp; positivity
    | succ n ih =>
      rcases lt_or_ge n m with hn | hn
      · refine (sum_le_card_nsmul _ _ C fun k _ => h1 _).trans ?_
        rw [card_range,nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hC).trans
          (le_add_of_nonneg_left (sum_nonneg fun k _ => abs_nonneg _))
      · rw [← Nat.sub_add_cancel hn,add_assoc,add_comm m,← add_assoc,
          ← sum_range_add_sum_Ico _ (Nat.le_add_left m (n-m+1)),sum_Ico_eq_sum_range,
          add_comm (∑ k ∈ range m, _)]
        refine add_le_add ?_ ((sum_le_card_nsmul _ _ C fun k _ => h1 _).trans
          (by rw [card_range,nsmul_eq_mul]))
        rw [Nat.add_sub_cancel]
        simp only [Nat.add_sub_cancel_left]
        exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_right _ _))
          fun _ _ _ => abs_nonneg _
  refine ⟨C + m*C,fun k => (h1 _).trans (le_add_of_nonneg_right (by positivity)),?_⟩
  filter_upwards [h2,hd.diverges.eventually_ge_atTop 1] with n h h'
  have := mul_le_mul_of_nonneg_left h' (show 0 ≤ m*C by positivity)
  linarith [h3 n]

theorem of_eventually (hd : Divergent d) (ht : Mild d t)
    (h : ∀ᶠ k in atTop, |s k| ≤ |t k|) : Mild d s := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  have he : s = (fun k => if k < m then s k else 0) + fun k => if k < m then 0 else s k :=
    funext fun k => by simp only [Pi.add_apply]; split_ifs <;> simp
  rw [he]
  refine .add (.of_summable hd (summable_of_ne_finset_zero (s := range m) fun k hk => ?_))
    (ht.mono fun k => ?_)
  · rw [mem_range] at hk
    simp only [hk,ite_false,abs_zero]
  · split_ifs with hk
    · rw [abs_zero]; exact abs_nonneg _
    · exact hm k (not_lt.mp hk)

end Mild

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
