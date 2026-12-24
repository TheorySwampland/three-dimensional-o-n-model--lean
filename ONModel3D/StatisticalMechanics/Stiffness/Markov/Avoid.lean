module

public import ONModel3D.StatisticalMechanics.Stiffness.Mark.PathLinear
import Mathlib.Tactic

/-! Open paths which avoid a set of sites. A path which avoids one set but not a
larger one visits one of the added pieces, so the loss of weight is at most
the sum of the losses for the single pieces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open Function FixedCenter.Large.Wick
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {g : V → (V → ℝ) → ℝ}
  {S U : Set V}

/-- The coupling of the sites outside `S`. -/
def off (J : V → V → ℝ) (S : Set V) (x y : V) : ℝ := if x ∈ S ∨ y ∈ S then 0 else J x y

/-- Open paths with `n` steps which avoid `S`. -/
def miss (J : V → V → ℝ) (g : V → (V → ℝ) → ℝ) (S : Set V) (n : ℕ) (i : V) (r : V → ℝ) : ℝ :=
  if i ∈ S then 0 else walk (off J S) g n i r

/-- All open paths which avoid `S`. -/
def avoiding (J : V → V → ℝ) (g : V → (V → ℝ) → ℝ) (S : Set V) (i : V) (r : V → ℝ) : ℝ :=
  if i ∈ S then 0 else path (off J S) g i r

omit [Fintype V] in
theorem sweep_sub (i : V) {f k : (V → ℝ) → ℝ} (hk : Continuous k) (hf : Continuous f)
    (r : V → ℝ) : sweep i (fun r => k r + (-1) * f r) r = sweep i k r - sweep i f r := by
  have hf' : Continuous fun r => (-1) * f r := continuous_const.mul hf
  rw [congrFun (sweep_add i hk hf') r,congrFun (sweep_const_mul i (-1) f) r]
  ring

omit [Fintype V] in
theorem sweep_mono (i : V) {f k : (V → ℝ) → ℝ} (hf : Continuous f) (hk : Continuous k)
    (h : ∀ r, f r ≤ k r) (r : V → ℝ) : sweep i f r ≤ sweep i k r := by
  have h₁ := sweep_nonneg i (f := fun r => k r + (-1) * f r) (fun r => by linarith [h r]) r
  rw [sweep_sub i hk hf] at h₁
  linarith

omit [Fintype V] [DecidableEq V] in
theorem off_empty : off J ∅ = J := by
  funext x y
  simp [off]

omit [Fintype V] [DecidableEq V] in
theorem off_nonneg (hJ : ∀ x y, 0 ≤ J x y) (S : Set V) (x y : V) : 0 ≤ off J S x y := by
  unfold off
  split_ifs
  exacts [le_rfl,hJ x y]

theorem avoiding_empty (i : V) (r : V → ℝ) : avoiding J g ∅ i r = path J g i r := by
  simp [avoiding,off_empty]

theorem avoiding_of_mem {i : V} (h : i ∈ S) (r : V → ℝ) : avoiding J g S i r = 0 := ite_eq_left h

theorem miss_of_mem {i : V} (h : i ∈ S) (n : ℕ) (r : V → ℝ) : miss J g S n i r = 0 := ite_eq_left h

theorem miss_zero {i : V} (h : i ∉ S) (r : V → ℝ) : miss J g S 0 i r = sweep i (g i) r :=
  ite_eq_right h

variable (hg : ∀ i, Continuous (g i))
include hg

theorem continuous_miss (S : Set V) (n : ℕ) (i : V) : Continuous (miss J g S n i) := by
  unfold miss
  split_ifs
  exacts [continuous_const,continuous_walk hg n i]

theorem miss_succ {i : V} (h : i ∉ S) (n : ℕ) (r : V → ℝ) :
    miss J g S (n+1) i r = ∑ x, J i x * sweep i (miss J g S n x) r := by
  have h₁ : miss J g S (n+1) i r = sweep i (fun r => ∑ x, off J S i x * walk (off J S) g n x r) r :=
    ite_eq_right h
  have h₂ : (fun r => ∑ x, off J S i x * walk (off J S) g n x r) =
      fun r => ∑ x, J i x * miss J g S n x r := by
    funext r
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ S <;> simp [off,miss,h,hx]
  have hc (x : V) : Continuous fun r => J i x * miss J g S n x r :=
    continuous_const.mul (continuous_miss hg S n x)
  rw [h₁,h₂,congrFun (sweep_sum i Finset.univ hc) r]
  exact Finset.sum_congr rfl fun x _ => congrFun (sweep_const_mul i (J i x) _) r

theorem hasSum_miss (S : Set V) (i : V) (r : V → ℝ) :
    HasSum (fun n => miss J g S n i r) (avoiding J g S i r) := by
  by_cases h : i ∈ S
  · simp only [miss,avoiding,ite_eq_left h]
    exact hasSum_zero
  · simp only [miss,avoiding,ite_eq_right h]
    exact (summable_walk hg i r).hasSum

variable (hJ : ∀ x y, 0 ≤ J x y) (hg0 : ∀ i r, 0 ≤ g i r)
include hJ hg0

theorem miss_nonneg (S : Set V) (n : ℕ) : ∀ i r, 0 ≤ miss J g S n i r := by
  induction n with
  | zero =>
    intro i r
    by_cases h : i ∈ S
    · rw [miss_of_mem h]
    · rw [miss_zero h]
      exact sweep_nonneg i (hg0 i) r
  | succ n ih =>
    intro i r
    by_cases h : i ∈ S
    · rw [miss_of_mem h]
    · rw [miss_succ hg h]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (hJ i x) (sweep_nonneg i (ih x) r)

theorem miss_anti (h : S ⊆ U) (n : ℕ) : ∀ i r, miss J g U n i r ≤ miss J g S n i r := by
  induction n with
  | zero =>
    intro i r
    by_cases hU : i ∈ U
    · rw [miss_of_mem hU]
      exact miss_nonneg hg hJ hg0 S 0 i r
    · rw [miss_zero hU,miss_zero fun hS => hU (h hS)]
  | succ n ih =>
    intro i r
    by_cases hU : i ∈ U
    · rw [miss_of_mem hU]
      exact miss_nonneg hg hJ hg0 S _ i r
    · rw [miss_succ hg hU,miss_succ hg fun hS => hU (h hS)]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (sweep_mono i (continuous_miss hg U n x) (continuous_miss hg S n x) (ih x) r) (hJ i x)

/-- The loss from a larger obstacle is at most the sum of the losses from its pieces. -/
theorem miss_loss_le {κ : Type*} [Fintype κ] {T : κ → Set V} (hS : S ⊆ U) (hT : ∀ k, T k ⊆ U)
    (hU : ∀ x ∈ U, x ∈ S ∨ ∃ k, x ∈ T k) (n : ℕ) : ∀ i r, miss J g S n i r - miss J g U n i r ≤
      ∑ k, (miss J g ∅ n i r - miss J g (T k) n i r) := by
  have hpos (n : ℕ) (k : κ) (i : V) (r : V → ℝ) : 0 ≤ miss J g ∅ n i r - miss J g (T k) n i r :=
    sub_nonneg.mpr (miss_anti hg hJ hg0 (Set.empty_subset _) n i r)
  have hin {i : V} (hi : i ∈ U) (n : ℕ) (r : V → ℝ) : miss J g S n i r - miss J g U n i r ≤
      ∑ k, (miss J g ∅ n i r - miss J g (T k) n i r) := by
    rw [miss_of_mem hi,sub_zero]
    rcases hU i hi with h | ⟨k,hk⟩
    · rw [miss_of_mem h]
      exact Finset.sum_nonneg fun k _ => hpos n k i r
    · refine le_trans ?_ (Finset.single_le_sum (f := fun k => miss J g ∅ n i r -
        miss J g (T k) n i r) (fun k _ => hpos n k i r) (Finset.mem_univ k))
      rw [miss_of_mem hk,sub_zero]
      exact miss_anti hg hJ hg0 (Set.empty_subset _) n i r
  induction n with
  | zero =>
    intro i r
    by_cases hi : i ∈ U
    · exact hin hi 0 r
    · rw [miss_zero hi,miss_zero fun h => hi (hS h),sub_self]
      exact Finset.sum_nonneg fun k _ => hpos 0 k i r
  | succ n ih =>
    intro i r
    by_cases hi : i ∈ U
    · exact hin hi _ r
    have hc (A : Set V) (x : V) := continuous_miss (J := J) hg A n x
    let D (x : V) (r : V → ℝ) : ℝ := ∑ k, (miss J g ∅ n x r + (-1) * miss J g (T k) n x r) +
      (miss J g U n x r + (-1) * miss J g S n x r)
    have hD (x : V) (r : V → ℝ) : 0 ≤ D x r := by
      have h₁ := ih x r
      have h₂ : D x r = (∑ k, (miss J g ∅ n x r - miss J g (T k) n x r)) -
          (miss J g S n x r - miss J g U n x r) := by
        simp only [D,neg_one_mul,← sub_eq_add_neg]
        ring
      rw [h₂]
      linarith
    have hs (x : V) : sweep i (D x) r =
        (∑ k, (sweep i (miss J g ∅ n x) r - sweep i (miss J g (T k) n x) r)) -
          (sweep i (miss J g S n x) r - sweep i (miss J g U n x) r) := by
      have hk (A B : Set V) : Continuous fun r => miss J g A n x r + (-1) * miss J g B n x r :=
        (hc A x).add (continuous_const.mul (hc B x))
      have he (A B : Set V) : sweep i (fun r => miss J g A n x r + (-1) * miss J g B n x r) r =
          sweep i (miss J g A n x) r - sweep i (miss J g B n x) r :=
        sweep_sub i (hc A x) (hc B x) r
      have h₃ := congrFun (sweep_add i (f := fun r => ∑ k,
        (miss J g ∅ n x r + (-1) * miss J g (T k) n x r))
        (continuous_finsetSum _ fun k _ => hk ∅ (T k)) (hk U S)) r
      refine h₃.trans ?_
      rw [congrFun (sweep_sum i Finset.univ fun k => hk ∅ (T k)) r,he U S]
      simp only [he]
      ring
    have hsum : 0 ≤ ∑ x, J i x * sweep i (D x) r :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hJ i x) (sweep_nonneg i (hD x) r)
    rw [miss_succ hg hi,miss_succ hg (fun h => hi (hS h)),miss_succ hg (Set.notMem_empty i)]
    have h₄ (k : κ) := miss_succ (J := J) hg (fun h => hi (hT k h)) n r
    simp only [h₄]
    simp only [hs,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib] at hsum ⊢
    rw [Finset.sum_comm (f := fun x k => J i x * sweep i (miss J g (T k) n x) r)] at hsum
    rw [Finset.sum_comm (f := fun x (_ : κ) => J i x * sweep i (miss J g ∅ n x) r)] at hsum
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
