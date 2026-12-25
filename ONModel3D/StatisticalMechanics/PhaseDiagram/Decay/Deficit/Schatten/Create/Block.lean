module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Factor
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Cost

/-! Sums over the diagonal blocks of a matrix, positive/creation.md, the notation and (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix

variable {m n r j τ : Type}

/-- The rows with the label `t`, the product with a coordinate projection on the left. -/
def rowPart [DecidableEq τ] (l : m → τ) (t : τ) (M : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun x y => if l x = t then M x y else 0

/-- The columns with the label `t`, the product with a coordinate projection on the right. -/
def columnPart [DecidableEq τ] (l : n → τ) (t : τ) (M : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun x y => if l y = t then M x y else 0

/-- A sum over positions, split by the label. -/
theorem sum_label {m τ : Type} [Fintype m] [Fintype τ] [DecidableEq τ] (l : m → τ)
    (f : τ → m → ℝ) : ∑ x, f (l x) x = ∑ t, ∑ x, if l x = t then f t x else 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by simp

/-- A double sum with a bound that becomes symmetric after an exchange of the two indices. -/
theorem sum_le_of_swap {m : Type} [Fintype m] (g F : m → m → ℝ)
    (h : ∀ x y, 2 * g x y ≤ F x y + F y x) : ∑ x, ∑ y, g x y ≤ ∑ x, ∑ y, F x y := by
  have h1 : ∑ x, ∑ y, 2 * g x y ≤ ∑ x, ∑ y, (F x y + F y x) :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h x y
  have h2 : ∑ x, ∑ y, F y x = ∑ x, ∑ y, F x y := Finset.sum_comm
  simp only [Finset.sum_add_distrib, h2, ← Finset.mul_sum] at h1
  linarith

section Entry

variable [DecidableEq τ]

theorem rowPart_apply (l : m → τ) (t : τ) (M : Matrix m n ℝ) (x : m) (y : n) :
    rowPart l t M x y = if l x = t then M x y else 0 := rfl

theorem columnPart_apply (l : n → τ) (t : τ) (M : Matrix m n ℝ) (x : m) (y : n) :
    columnPart l t M x y = if l y = t then M x y else 0 := rfl

theorem transpose_rowPart (l : m → τ) (t : τ) (M : Matrix m n ℝ) :
    (rowPart l t M)ᵀ = columnPart l t Mᵀ := rfl

theorem transpose_columnPart (l : n → τ) (t : τ) (M : Matrix m n ℝ) :
    (columnPart l t M)ᵀ = rowPart l t Mᵀ := rfl

theorem mul_columnPart [Fintype m] (l : n → τ) (t : τ) (N : Matrix r m ℝ)
    (M : Matrix m n ℝ) : N * columnPart l t M = columnPart l t (N * M) := by
  ext x y
  by_cases h : l y = t <;> simp [columnPart_apply, Matrix.mul_apply, h]

theorem rowPart_mul [Fintype n] (l : m → τ) (t : τ) (M : Matrix m n ℝ)
    (N : Matrix n r ℝ) : rowPart l t M * N = rowPart l t (M * N) := by
  ext x y
  by_cases h : l x = t <;> simp [rowPart_apply, Matrix.mul_apply, h]

/-- With a single label nothing is restricted. -/
theorem columnPart_eq_self {l : n → τ} {t : τ} (h : ∀ y, l y = t) (M : Matrix m n ℝ) :
    columnPart l t M = M := by ext x y; simp [columnPart, h]

theorem rowPart_eq_self {l : m → τ} {t : τ} (h : ∀ x, l x = t) (M : Matrix m n ℝ) :
    rowPart l t M = M := by ext x y; simp [rowPart, h]

end Entry

variable [Fintype m] [Fintype n] [Fintype r] [DecidableEq n]

theorem norm_four_sq (M : Matrix m n ℝ) : norm 4 M ^ 2 = norm 2 (Mᵀ * M) := by
  rw [norm_transpose_mul_self (by norm_num)]; norm_num

theorem norm_four_sq_row [DecidableEq m] (M : Matrix m n ℝ) : norm 4 M ^ 2 = norm 2 (M * Mᵀ) := by
  have h := norm_four_sq Mᵀ
  rwa [norm_transpose (by norm_num), transpose_transpose] at h

theorem norm_four_pow_row [DecidableEq m] (M : Matrix m n ℝ) :
    norm 4 M ^ 4 = ∑ x, ∑ y, (M * Mᵀ) x y ^ 2 := by
  rw [← norm_two_sq, ← norm_four_sq_row, ← pow_mul]

theorem norm_two_mul_le [DecidableEq r] (A : Matrix m r ℝ) (B : Matrix r n ℝ) :
    norm 2 (A * B) ≤ norm 4 A * norm 4 B :=
  norm_mul_le (by norm_num) (by norm_num) (by norm_num) A B

/-- The fourth norm is at most the Hilbert-Schmidt norm. -/
theorem norm_four_le_two (M : Matrix m n ℝ) : norm 4 M ≤ norm 2 M := by
  refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (norm_nonneg _ _) ?_
  rw [norm_four_pow, show norm 2 M ^ 4 = norm 2 M ^ 2 * norm 2 M ^ 2 by ring, norm_two_sq,
    Finset.sum_comm (f := fun x y => M x y ^ 2), Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
    rw [Matrix.mul_apply]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

variable [Fintype τ] [DecidableEq τ]

/-- The squares of the entries split over the column blocks. -/
theorem sum_columnPart_two (l : n → τ) (M : Matrix m n ℝ) :
    ∑ t, norm 2 (columnPart l t M) ^ 2 = norm 2 M ^ 2 := by
  simp only [norm_two_sq, columnPart_apply, ite_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp

theorem sum_rowPart_two [DecidableEq m] (l : m → τ) (M : Matrix m n ℝ) :
    ∑ t, norm 2 (rowPart l t M) ^ 2 = norm 2 M ^ 2 := by
  have h := sum_columnPart_two l Mᵀ
  simpa only [← transpose_rowPart, norm_transpose (p := 2) (by norm_num)] using h

/-- The fourth powers over the column blocks. -/
theorem sum_columnPart_four (l : n → τ) (M : Matrix m n ℝ) :
    ∑ t, norm 4 (columnPart l t M) ^ 4 ≤ norm 4 M ^ 4 := by
  have h (t : τ) (x y : n) : ((columnPart l t M)ᵀ * columnPart l t M) x y ^ 2 =
      if l x = t then (if l y = l x then (Mᵀ * M) x y ^ 2 else 0) else 0 := by
    rw [transpose_columnPart, rowPart_mul, mul_columnPart, rowPart_apply, columnPart_apply]
    by_cases hx : l x = t
    · subst hx; by_cases hy : l y = l x <;> simp [hy]
    · simp [hx]
  simp only [norm_four_pow, h]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Finset.sum_ite_eq]
  split_ifs <;> simp [sq_nonneg]

theorem sum_rowPart_four [DecidableEq m] (l : m → τ) (M : Matrix m n ℝ) :
    ∑ t, norm 4 (rowPart l t M) ^ 4 ≤ norm 4 M ^ 4 := by
  have h := sum_columnPart_four l Mᵀ
  simpa only [← transpose_rowPart, norm_transpose (p := 4) (by norm_num)] using h

theorem norm_columnPart_le (l : n → τ) (t : τ) (M : Matrix m n ℝ) :
    norm 4 (columnPart l t M) ≤ norm 4 M :=
  le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (norm_nonneg _ _)
    ((Finset.single_le_sum (f := fun t => norm 4 (columnPart l t M) ^ 4)
      (fun _ _ => pow_nonneg (norm_nonneg _ _) _) (Finset.mem_univ t)).trans
      (sum_columnPart_four l M))

theorem norm_rowPart_le [DecidableEq m] (l : m → τ) (t : τ) (M : Matrix m n ℝ) :
    norm 4 (rowPart l t M) ≤ norm 4 M := by
  have h := norm_columnPart_le l t Mᵀ
  simpa only [← transpose_rowPart, norm_transpose (p := 4) (by norm_num)] using h

/-- The fourth powers over the diagonal blocks. -/
theorem sum_part_four [DecidableEq m] (l : m → τ) (l' : n → τ) (M : Matrix m n ℝ) :
    ∑ t, norm 4 (rowPart l t (columnPart l' t M)) ^ 4 ≤ norm 4 M ^ 4 :=
  (Finset.sum_le_sum fun t _ => pow_le_pow_left₀ (norm_nonneg _ _)
    (norm_rowPart_le l t _) 4).trans (sum_columnPart_four l' M)

/-- The square of the fourth norm is subadditive over a decomposition of the Gram matrix. -/
theorem norm_sq_le_of_gram [Fintype j] (V : Matrix r n ℝ)
    (W : j → Matrix m n ℝ) (h : Vᵀ * V = ∑ i, (W i)ᵀ * W i) :
    norm 4 V ^ 2 ≤ ∑ i, norm 4 (W i) ^ 2 := by
  rw [norm_four_sq, h]
  refine (norm_sum_le (by norm_num) _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_four_sq]

/-- The operator norm from the quadratic form. -/
theorem top_le_of_form {c : ℝ} (hc : 0 ≤ c) (M : Matrix m n ℝ)
    (H : ∀ f : n → ℝ, (M *ᵥ f) ⬝ᵥ (M *ᵥ f) ≤ c ^ 2 * (f ⬝ᵥ f)) : top M ≤ c := by
  rw [top_le_iff hc, Below, posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun f => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; simp
  · have := H f
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, smul_eq_mul]
    linarith

theorem form_le_of_top {c : ℝ} (hc : 0 ≤ c) (M : Matrix m n ℝ) (h : top M ≤ c)
    (f : n → ℝ) : (M *ᵥ f) ⬝ᵥ (M *ᵥ f) ≤ c ^ 2 * (f ⬝ᵥ f) := by
  rw [top_le_iff hc, Below, posSemidef_iff_dotProduct_mulVec] at h
  have := h.2 f
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, smul_eq_mul] at this
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
