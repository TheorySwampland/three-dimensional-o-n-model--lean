module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation.Inverse
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Data.Fintype.Pi

/-! # Reindexing a causal geometric convolution over finite sets -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation

open Finset Filter

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- All preimages of a finite set after advancing k places along axis i. -/
def past (i : ι) (k : ℕ) (s : Finset (ι → ℕ)) : Finset (ι → ℕ) :=
  (s.filter fun n => k ≤ n i).image fun n => Function.update n i (n i-k)

theorem tendsto_past (i : ι) (k : ℕ) : Tendsto (past i k) atTop atTop := by
  refine tendsto_atTop_finset_of_monotone ?_ ?_
  · intro s t h
    exact image_mono _ (filter_subset_filter _ h)
  · intro n
    let m := Function.update n i (n i+k)
    refine ⟨{m},mem_image.mpr ⟨m,mem_filter.mpr ⟨mem_singleton_self _,?_⟩,?_⟩⟩
    · simp [m]
    · simp [m]

omit [Fintype ι] in
private theorem undo_shift {i : ι} {k : ℕ} {m : ι → ℕ} (h : k ≤ m i) :
    (fun n : ι → ℕ => Function.update n i (n i+k)) (Function.update m i (m i-k)) = m := by
  simp [Nat.sub_add_cancel h]

private theorem sum_past (i : ι) (q : ℝ) (g : (ι → ℕ) → E) (s : Finset (ι → ℕ)) (k : ℕ) :
    ∑ n ∈ s, (if k ≤ n i then q^k • g (Function.update n i (n i-k)) else 0) =
      q^k • ∑ n ∈ past i k s, g n := by
  rw [← sum_filter,past,sum_image,smul_sum]
  intro x hx y hy he
  exact (undo_shift (mem_filter.mp hx).2).symm.trans ((congrArg
    (fun n : ι → ℕ => Function.update n i (n i+k)) he).trans (undo_shift (mem_filter.mp hy).2))

theorem sum_restore (i : ι) (q : ℝ) (g : (ι → ℕ) → E) (s : Finset (ι → ℕ)) :
    ∑ n ∈ s, restore i q g n = ∑' k : ℕ, q^k • ∑ n ∈ past i k s, g n := by
  let f (n : ι → ℕ) (k : ℕ) :=
    if k ≤ n i then q^k • g (Function.update n i (n i-k)) else 0
  have hz (n : ι → ℕ) : ∀ k ∉ range (n i+1), f n k = 0 := by
    intro k hk
    rw [mem_range] at hk
    exact ite_eq_right (by omega)
  have hm (n : ι → ℕ) : restore i q g n = ∑' k, f n k := by
    rw [tsum_eq_sum (hz n),restore]
    exact sum_congr rfl fun k hk => (ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hk))).symm
  simp only [hm]
  rw [← Summable.tsum_finsetSum (f := f) (fun n _ => summable_of_ne_finset_zero (hz n))]
  exact tsum_congr (sum_past i q g s)
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation
end
