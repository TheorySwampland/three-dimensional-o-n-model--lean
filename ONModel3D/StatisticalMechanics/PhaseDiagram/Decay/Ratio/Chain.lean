module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Matrix
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Basis

/-! The square of a long sum of single steps costs one logarithm when the
reflected norms are orthogonalized in the past and the readings telescope in
the future, non-gaussianity/summable/triangle.md. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio

open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The inputs on a chain of `n` steps `ξ`: the reading `R x j` of the past
combination `x` at the scale `j`, its flux `P x j`, its own flux `L x j`, and
its reflected square `K k x` at the `k`-th cut. -/
structure Chain (n g : ℕ) (C ε : ℝ) (A : LinearMap.BilinForm ℝ E) (ξ : ℕ → E)
    (μ e : ℕ → ℝ) (R P L : E → ℕ → ℝ) (K : ℕ → E → ℝ) : Prop where
  constant : 0 ≤ C
  slack : 0 ≤ ε
  cost : ∀ j, 0 ≤ μ j
  error : ∀ j, 0 ≤ e j
  symm : A.IsSymm
  positive : ∀ m < n, ∀ x ∈ Submodule.span ℝ (ξ '' Set.Iio m), 0 < A (ξ m - x) (ξ m - x)
  diagonal : ∀ j < n, A (ξ j) (ξ j) ≤ C * μ j + ε
  read : ∀ i j, i < j → j < n → ∀ x ∈ Submodule.span ℝ (ξ '' Set.Iic i),
    A x (ξ j) = R x j - R x (j + 1)
  square : ∀ k x, 0 ≤ K k x
  trace : ∀ k < n, ∀ f : ℕ → E, (∀ i ≤ k, f i ∈ Submodule.span ℝ (ξ '' Set.Iic k)) →
    (∀ i ≤ k, ∀ j ≤ k, A (f i) (f j) = if i = j then 1 else 0) →
    ∑ i ∈ range (k + 1), K k (f i) ≤ C
  flux : ∀ k < n, ∀ x ∈ Submodule.span ℝ (ξ '' Set.Iic k), ∀ j, k + g ≤ j → j ≤ n →
    0 ≤ L x j ∧ L x j ≤ C * K k x
  shell : ∀ k < n, ∀ x ∈ Submodule.span ℝ (ξ '' Set.Iic k), ∀ j, k + g ≤ j → j ≤ n →
    (R x j - P x j) ^ 2 ≤ C * K k x * e j
  antitone : ∀ k < n, ∀ x ∈ Submodule.span ℝ (ξ '' Set.Iic k), ∀ j, k + g ≤ j → j < n →
    L x (j + 1) ≤ L x j
  step : ∀ k < n, ∀ x ∈ Submodule.span ℝ (ξ '' Set.Iic k), ∀ j, k + g ≤ j → j < n →
    (P x j - P x (j + 1)) ^ 2 ≤ (L x j - L x (j + 1)) * μ j
  left : ∀ j < n, e j ≤ μ j
  right : ∀ j < n, e (j + 1) ≤ μ j

theorem telescope (f : ℕ → ℝ) {a n : ℕ} (h : a ≤ n) :
    ∑ j ∈ Ico a n, (f j - f (j + 1)) = f a - f n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih => rw [sum_Ico_succ_top h, ih]; ring

variable {n g : ℕ} {C ε : ℝ} {A : LinearMap.BilinForm ℝ E} {ξ : ℕ → E}
  {μ e : ℕ → ℝ} {R P L : E → ℕ → ℝ} {K : ℕ → E → ℝ}

/-- The matrix of the flux differences after `2 g` steps. -/
noncomputable def future (g : ℕ) (μ : ℕ → ℝ) (P : E → ℕ → ℝ) (f : ℕ → E) (i j : ℕ) : ℝ :=
  if i + 2 * g ≤ j then (P (f i) j - P (f i) (j + 1)) / √(μ j) else 0

variable {f : ℕ → E}

theorem Chain.past (h : Chain n g C ε A ξ μ e R P L K) (hf : Ordered A ξ n f)
    {i k : ℕ} (hik : i ≤ k) (hk : k < n) : f i ∈ Submodule.span ℝ (ξ '' Set.Iic k) :=
  have _ := h.constant
  Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hik)) (hf.mem i (by omega))

theorem Chain.total (h : Chain n g C ε A ξ μ e R P L K) (hf : Ordered A ξ n f)
    {k : ℕ} (hk : k < n) : ∑ i ∈ range (k + 1), K k (f i) ≤ C :=
  h.trace k hk f (fun _ hi => h.past hf hi hk)
    fun i hi j hj => hf.unit i (by omega) j (by omega)

theorem Chain.single (h : Chain n g C ε A ξ μ e R P L K) (hf : Ordered A ξ n f)
    {i : ℕ} (hi : i < n) : K i (f i) ≤ C :=
  (single_le_sum (f := fun j => K i (f j)) (fun _ _ => h.square _ _)
    (mem_range.mpr (Nat.lt_succ_self i))).trans (h.total hf hi)

theorem Chain.entry (h : Chain n g C ε A ξ μ e R P L K) (hf : Ordered A ξ n f)
    {i j k : ℕ} (hik : i ≤ k) (hk : k < n) (hkj : k + g ≤ j) (hj : j < n) :
    future g μ P f i j ^ 2 ≤ L (f i) j - L (f i) (j + 1) := by
  have hs := h.step k hk _ (h.past hf hik hk) j hkj hj
  have ha := h.antitone k hk _ (h.past hf hik hk) j hkj hj
  rw [future]
  split_ifs
  · rcases (h.cost j).eq_or_lt with h0 | hp
    · rw [← h0]
      simpa using ha
    · rw [div_pow, Real.sq_sqrt hp.le]
      exact (div_le_iff₀ hp).mpr hs
  · simpa using ha

/-- A row beyond a cut is at most the flux at the first scale. -/
theorem Chain.row (h : Chain n g C ε A ξ μ e R P L K) (hf : Ordered A ξ n f)
    {i k a : ℕ} (hik : i ≤ k) (hk : k < n) (ha : k + g ≤ a) :
    ∑ j ∈ Ico a n, future g μ P f i j ^ 2 ≤ C * K k (f i) := by
  rcases le_or_gt a n with han | han
  · refine (sum_le_sum fun j hj => h.entry hf hik hk (ha.trans (mem_Ico.mp hj).1)
      (mem_Ico.mp hj).2).trans ?_
    rw [telescope _ han]
    have h1 := h.flux k hk _ (h.past hf hik hk) a ha han
    have h2 := h.flux k hk _ (h.past hf hik hk) n (ha.trans han) le_rfl
    linarith
  · rw [Ico_eq_empty (by omega), sum_empty]
    exact mul_nonneg h.constant (h.square _ _)

/-- Every rectangle above a cut has a bounded square sum. -/
theorem Chain.rectangle (h : Chain n g C ε A ξ μ e R P L K) (hf : Ordered A ξ n f)
    {k : ℕ} (hk : k < n) :
    ∑ i ∈ range (k + 1), ∑ j ∈ Ico (k + 1) n, future g μ P f i j ^ 2 ≤ 2 * C ^ 2 := by
  have hC := h.constant
  -- the rows that end well before the cut
  have h1 : ∑ i ∈ range (k + 1), (if i + g ≤ k then
      ∑ j ∈ Ico (k + 1) n, future g μ P f i j ^ 2 else 0) ≤ C ^ 2 := by
    rcases le_or_gt g k with hgk | hgk
    · rw [← sum_filter]
      have he : (range (k + 1)).filter (fun i => i + g ≤ k) = range (k - g + 1) := by
        ext i
        simp only [mem_filter, mem_range]
        omega
      rw [he, sq]
      refine (sum_le_sum fun i hi => h.row hf (k := k - g) (a := k + 1)
        (Nat.lt_succ_iff.mp (mem_range.mp hi)) (by omega) (by omega)).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h.total hf (by omega)) hC
    · rw [sum_eq_zero]
      · positivity
      · intro i _
        exact ite_eq_right (by omega)
  -- the remaining rows start well after the cut
  have h2 : ∑ i ∈ range (k + 1), (if i + g ≤ k then 0 else
      ∑ j ∈ Ico (k + 1) n, future g μ P f i j ^ 2) ≤ C ^ 2 := by
    rw [sq]
    refine le_trans (sum_le_sum (g := fun i => C * K k (f i)) fun i hi => ?_) ?_
    · have hi := Nat.lt_succ_iff.mp (mem_range.mp hi)
      split_ifs with hik
      · exact mul_nonneg hC (h.square _ _)
      · refine le_trans ?_ (h.row hf (a := k + g) hi hk le_rfl)
        have hz : ∀ j ∈ Ico (k + 1) n, j ∉ Ico (k + g) n → future g μ P f i j ^ 2 = 0 := by
          intro j hj hj'
          simp only [mem_Ico] at hj hj'
          rw [future, ite_eq_right (by omega)]
          simp
        by_cases hg : 1 ≤ g
        · exact (sum_subset (Ico_subset_Ico (by omega) le_rfl) hz).ge
        · omega
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h.total hf hk) hC
  rw [two_mul]
  refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio
end
