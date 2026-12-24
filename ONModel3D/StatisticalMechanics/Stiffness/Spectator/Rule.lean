module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Unique

/-! Following a loop one edge at a time. A family of open amplitudes which can be
extended by one edge and closed at its base point yields the loop gas -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal

variable {V D : Type*} [DecidableEq V] [Fintype V] [Fintype D] {s t : D → V} {f : D → ℝ≥0∞}

/-- The rules for an open strand which started at `x` and has reached `y`: it either
closes at `x`, or leaves `y` along one more edge. -/
structure Strand (s t : D → V) (f : D → ℝ≥0∞) (c : ℝ≥0∞) (Λ : ((V → ℕ) → ℝ≥0∞) → ℝ≥0∞) (x : V)
    (Γ : V → ((V → ℕ) → ℝ≥0∞) → ℝ≥0∞) : Prop where
  zero : ∀ y, Γ y (fun _ => 0) = 0
  leave : ∀ F : (V → ℕ) → ℝ≥0∞, Λ (fun m => (m x : ℝ≥0∞) * F m) =
    ∑ d, if s d = x then f d * Γ (t d) (fun m => F (m + unit x)) else 0
  extend : ∀ (y : V) (F : (V → ℕ) → ℝ≥0∞), Γ y F = (if y = x then c * Λ F else 0) +
    ∑ d, if s d = y then f d * Γ (t d) (fun m => F (m + unit y)) else 0

/-- Countable additivity of a functional of the counts. -/
def Additive (Λ : ((V → ℕ) → ℝ≥0∞) → ℝ≥0∞) : Prop := ∀ F, Λ F = ∑' k, F k * Λ (atom k)

variable {Λ : ((V → ℕ) → ℝ≥0∞) → ℝ≥0∞} {c : ℝ≥0∞} {x : V}

omit [DecidableEq V] in
theorem Additive.sum (h : Additive Λ) {ι : Type*} (S : Finset ι) (F : ι → (V → ℕ) → ℝ≥0∞) :
    Λ (fun m => ∑ i ∈ S, F i m) = ∑ i ∈ S, Λ (F i) := by
  rw [h]
  simp only [Finset.sum_mul]
  rw [Summable.tsum_finsetSum fun i _ => CompleteLattice.summable]
  exact Finset.sum_congr rfl fun i _ => (h _).symm

omit [DecidableEq V] in
theorem Additive.const_mul (h : Additive Λ) (r : ℝ≥0∞) (F : (V → ℕ) → ℝ≥0∞) :
    Λ (fun m => r * F m) = r * Λ F := by
  rw [h, h F, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun k => mul_assoc _ _ _

omit [DecidableEq V] in
theorem Additive.zero (h : Additive Λ) : Λ (fun _ => 0) = 0 := by
  rw [h]
  simp

/-- An additive functional along the walks. -/
theorem Additive.walk_succ (h : Additive Λ) (n : ℕ) (y : V) (F : (V → ℕ) → ℝ≥0∞) :
    Λ (walk s t f x (n + 1) y F) = ∑ d, if s d = y then
      f d * Λ (walk s t f x n (t d) fun m => F (m + unit y)) else 0 := by
  have hw : walk s t f x (n + 1) y F = fun m => ∑ d, (if s d = y then f d else 0) *
      walk s t f x n (t d) (fun m => F (m + unit y)) m := by
    funext m
    simp only [walk, walk_shift, ite_mul, zero_mul]
  rw [hw, h.sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [h.const_mul, ite_mul, zero_mul]

theorem Strand.expand {Γ : V → ((V → ℕ) → ℝ≥0∞) → ℝ≥0∞} (h : Additive Λ)
    (hΓ : Strand s t f c Λ x Γ) (N : ℕ) : ∀ (y : V) (F : (V → ℕ) → ℝ≥0∞),
      (∀ m, N ≤ ∑ z, m z → F m = 0) → Γ y F = ∑ n ∈ Finset.range N, c * Λ (walk s t f x n y F) := by
  induction N with
  | zero =>
    intro y F hF
    have h0 : F = fun _ => 0 := funext fun m => hF m (Nat.zero_le _)
    rw [h0, hΓ.zero, Finset.sum_range_zero]
  | succ N ih =>
    intro y F hF
    have hF' (m : V → ℕ) (hm : N ≤ ∑ z, m z) : F (m + unit y) = 0 := by
      refine hF _ ?_
      simp only [Pi.add_apply, Finset.sum_add_distrib, unit, Finset.sum_pi_single']
      simpa using hm
    rw [hΓ.extend, Finset.sum_range_succ']
    have h0 : c * Λ (walk s t f x 0 y F) = if y = x then c * Λ F else 0 := by
      by_cases hy : y = x
      · simp only [walk, hy, ite_true]
      · simp only [walk, hy, ite_false, h.zero, mul_zero]
    rw [h0, add_comm]
    refine congrArg (· + _) ?_
    simp only [h.walk_succ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : s d = y
    · simp only [hd, ite_true]
      rw [ih (t d) _ hF', Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => mul_left_comm _ _ _
    · simp [hd]

/-- The rules for open strands determine the functional. -/
theorem eq_soup_of_strand (h0 : Λ (atom 0) = 1) (h : Additive Λ)
    {Γ : V → V → ((V → ℕ) → ℝ≥0∞) → ℝ≥0∞} (hΓ : ∀ x, Strand s t f c Λ x (Γ x))
    (F : (V → ℕ) → ℝ≥0∞) :
    Λ F = soup (loopVisits s) (fun l => c * loopWeight s t f l) F 0 := by
  refine eq_soup c h0 h (fun x k => ?_) F
  have hm : (fun m : V → ℕ => (m x : ℝ≥0∞) * atom k m) = fun m => (k x : ℝ≥0∞) * atom k m := by
    funext m
    by_cases h : m = k
    · rw [h]
    · simp [atom, h]
  have hk (N : ℕ) (hN : ∑ z, k z ≤ N) (m : V → ℕ) (hm : N ≤ ∑ z, m z) :
      atom k (m + unit x) = 0 := by
    have h : m + unit x ≠ k := by
      intro h
      have h1 := congrArg (fun m : V → ℕ => ∑ z, m z) h
      simp only [Pi.add_apply, Finset.sum_add_distrib, unit, Finset.sum_pi_single'] at h1
      simp only [Finset.mem_univ, ite_true] at h1
      omega
    simp [atom, h]
  let N := ∑ z, k z
  have h1 : (k x : ℝ≥0∞) * Λ (atom k) =
      ∑ n ∈ Finset.range N, c * Λ (walk s t f x (n + 1) x (atom k)) := by
    rw [← h.const_mul, ← hm, (hΓ x).leave]
    simp only [h.walk_succ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : s d = x
    · simp only [hd, ite_true]
      rw [(hΓ x).expand h N (t d) _ (hk N le_rfl), Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => mul_left_comm _ _ _
    · simp [hd]
  rw [h1, ← Finset.mul_sum]
  refine congrArg (c * ·) (tsum_eq_sum fun n hn => ?_).symm
  have hz : walk s t f x (n + 1) x (atom k) = fun _ => 0 := by
    funext m
    by_contra hc
    have hs := walk_length_support hc
    rw [Finset.mem_range] at hn
    omega
  rw [hz, h.zero]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
