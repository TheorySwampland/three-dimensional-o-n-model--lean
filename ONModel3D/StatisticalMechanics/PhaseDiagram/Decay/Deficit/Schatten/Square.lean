module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Product
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Square.Symmetric

/-! The square function of a matrix martingale on a regular finite tree, used in
positive/dominance.md and positive/creation.md. A rectangular matrix becomes symmetric by
its dilation, which carries both conditional squares at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix Finset

variable {Ω : Type} [Fintype Ω] {T : Tree Ω}
variable {m n : Type} [Fintype m] [Fintype n]

/-- The symmetric dilation of a matrix. -/
def dilate (M : Matrix m n ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks 0 M Mᵀ 0

omit [Fintype m] [Fintype n] in
theorem dilate_transpose (M : Matrix m n ℝ) : (dilate M)ᵀ = dilate M := by
  simp only [dilate, fromBlocks_transpose, transpose_zero, transpose_transpose]

omit [Fintype m] [Fintype n] in
theorem dilate_sub (M N : Matrix m n ℝ) : dilate M - dilate N = dilate (M - N) := by
  simp only [dilate, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero, add_zero,
    transpose_add, transpose_neg]

theorem dilate_mul_self (M : Matrix m n ℝ) :
    dilate M * dilate M = fromBlocks (M * Mᵀ) 0 0 (Mᵀ * M) := by
  simp only [dilate, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]

omit [Fintype m] [Fintype n] in
theorem cond_dilate (s : ℕ) (M : Ω → Matrix m n ℝ) (ω : Ω) :
    T.cond s (fun ω => dilate (M ω)) ω = dilate (T.cond s M ω) := by
  simp only [Tree.cond_apply]
  ext (i | i) (j | j) <;> simp [dilate, Matrix.sum_apply]

omit [Fintype m] [Fintype n] in
theorem cond_fromBlocks (s : ℕ) (A : Ω → Matrix m m ℝ) (B : Ω → Matrix n n ℝ) (ω : Ω) :
    T.cond s (fun ω => fromBlocks (A ω) 0 0 (B ω)) ω =
      fromBlocks (T.cond s A ω) 0 0 (T.cond s B ω) := by
  simp only [Tree.cond_apply]
  ext (i | i) (j | j) <;> simp [Matrix.sum_apply]

theorem bracket_dilate (M : ℕ → Ω → Matrix m n ℝ) (S : ℕ) (ω : Ω) :
    bracket T (fun s ω => dilate (M s ω)) S ω = fromBlocks
      (∑ s ∈ range S, T.cond s (fun ω => (M (s+1) ω - M s ω) * (M (s+1) ω - M s ω)ᵀ) ω) 0 0
      (∑ s ∈ range S, T.cond s (fun ω => (M (s+1) ω - M s ω)ᵀ * (M (s+1) ω - M s ω)) ω) := by
  simp only [bracket, gain, dilate_sub, dilate_mul_self, cond_fromBlocks]
  ext (i | i) (j | j) <;> simp [Matrix.sum_apply]

theorem trace_mul_self_eq [DecidableEq n] {A : Matrix n n ℝ} (h : A.PosSemidef) :
    trace (A * A) = norm 2 A ^ 2 := by
  have h1 : Aᵀ = A := by
    have := h.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have h2 := trace_transpose_mul_eq A A
  rw [h1, Fintype.sum_prod_type, sum_comm] at h2
  rw [h2, norm_two_sq]
  simp only [sq]

theorem norm_four_pow_le [DecidableEq n] (M : Matrix m n ℝ) :
    norm 4 M ^ 4 ≤ quartic (dilate M) := by
  have h1 : (Mᵀ * M).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M
  have h2 : (M * Mᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose M
  rw [quartic, dilate_mul_self, fromBlocks_multiply, trace_fromBlocks, norm_four_pow,
    ← norm_two_sq, ← trace_mul_self_eq h1]
  simp only [Matrix.mul_zero, zero_add, add_zero]
  linarith [trace_posSemidef_mul_nonneg h2 h2]

/-- A bound for the mean of a natural power is a bound for the moment norm. -/
theorem Tree.moment_le_of_mean_pow_le (T : Tree Ω) {X Y : Ω → ℝ} {k : ℕ} (hk : 0 < k) {C : ℝ}
    (hC : 0 ≤ C) (h : T.mean (fun ω => |X ω| ^ k) ≤ C * T.mean fun ω => |Y ω| ^ k) :
    T.moment k X ≤ C ^ (1 / (k:ℝ)) * T.moment k Y := by
  have hk0 : (0:ℝ) < k := Nat.cast_pos.2 hk
  have h1 := T.moment_nonneg k Y
  rw [T.moment_le_iff hk0 (by positivity), Real.mul_rpow (by positivity) h1, one_div,
    Real.rpow_inv_rpow hC hk0.ne', T.moment_rpow hk0]
  simpa only [Real.rpow_natCast] using h

/-- The square function of a matrix martingale on a regular tree. The constant depends on
the moment and on the regularity only. -/
theorem matrix_square (r : ℕ) (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ) : ∃ C, 0 ≤ C ∧
    ∀ (Ω : Type) [Fintype Ω] (T : Tree Ω), T.Regular κ →
      ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
        (M : ℕ → Ω → Matrix m n ℝ), T.Martingale M → M 0 = 0 → ∀ S : ℕ,
      T.moment (4*r) (fun ω => norm 4 (M S ω)) ≤ C * T.moment (4*r) fun ω => √(
        norm 2 (∑ s ∈ range S,
          T.cond s (fun ω => (M (s+1) ω - M s ω)ᵀ * (M (s+1) ω - M s ω)) ω) +
        norm 2 (∑ s ∈ range S,
          T.cond s (fun ω => (M (s+1) ω - M s ω) * (M (s+1) ω - M s ω)ᵀ) ω)) := by
  obtain ⟨n₀,rfl⟩ : ∃ n₀, r = n₀ + 1 := ⟨r-1,by omega⟩
  obtain ⟨C,hC,h⟩ := symmetric_square n₀ hκ
  refine ⟨C ^ (1 / ((4 * (n₀+1) : ℕ):ℝ)), by positivity,
    fun Ω _ T hT m n _ _ _ _ M hM h0 S => ?_⟩
  have h1 := h Ω T hT (m ⊕ n) (fun s ω => dilate (M s ω))
    (fun s => funext fun ω => by rw [cond_dilate, ← hM s]) (fun s ω => dilate_transpose _)
    (funext fun ω => by simp [h0, dilate]) S
  rw [show (4 * ((n₀ + 1 : ℕ) : ℝ)) = ((4 * (n₀+1) : ℕ) : ℝ) by push_cast; ring]
  refine T.moment_le_of_mean_pow_le (by omega) hC ?_
  refine (Tree.mean_mono fun ω => ?_).trans
    (h1.trans (mul_le_mul_of_nonneg_left (Tree.mean_mono fun ω => ?_) hC))
  · rw [abs_of_nonneg (norm_nonneg 4 _), pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (norm_nonneg 4 _) 4) (norm_four_pow_le _) _
  · have p1 (s : ℕ) (ω : Ω) := Tree.cond_posSemidef (T := T) (s := s)
      (X := fun ω => (M (s+1) ω - M s ω)ᵀ * (M (s+1) ω - M s ω)) (fun ω => by
        simpa only [conjTranspose_eq_transpose_of_trivial] using
          posSemidef_conjTranspose_mul_self (M (s+1) ω - M s ω)) ω
    have p2 (s : ℕ) (ω : Ω) := Tree.cond_posSemidef (T := T) (s := s)
      (X := fun ω => (M (s+1) ω - M s ω) * (M (s+1) ω - M s ω)ᵀ) (fun ω => by
        simpa only [conjTranspose_eq_transpose_of_trivial] using
          posSemidef_self_mul_conjTranspose (M (s+1) ω - M s ω)) ω
    rw [bracket_dilate, fromBlocks_multiply, trace_fromBlocks]
    simp only [Matrix.mul_zero, zero_add, add_zero]
    rw [trace_mul_self_eq (posSemidef_sum _ fun s _ => p1 s ω),
      trace_mul_self_eq (posSemidef_sum _ fun s _ => p2 s ω), abs_of_nonneg (Real.sqrt_nonneg _),
      show 4 * (n₀+1) = 2 * (2 * (n₀+1)) by ring, pow_mul, Real.sq_sqrt
        (add_nonneg (norm_nonneg 2 _) (norm_nonneg 2 _)), pow_mul]
    refine pow_le_pow_left₀ (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_ _
    rw [add_sq]
    linarith [mul_nonneg (norm_nonneg 2 (∑ s ∈ range S,
        T.cond s (fun ω => (M (s+1) ω - M s ω)ᵀ * (M (s+1) ω - M s ω)) ω))
      (norm_nonneg 2 (∑ s ∈ range S,
        T.cond s (fun ω => (M (s+1) ω - M s ω) * (M (s+1) ω - M s ω)ᵀ) ω))]

/-- The square function if both conditional squares are bounded by a constant. -/
theorem matrix_square_bounded (r : ℕ) (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ) : ∃ C, 0 ≤ C ∧
    ∀ (Ω : Type) [Fintype Ω] (T : Tree Ω), T.Regular κ →
      ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
        (M : ℕ → Ω → Matrix m n ℝ), T.Martingale M → M 0 = 0 → ∀ (S : ℕ) (b : ℝ), 0 ≤ b →
      (∀ ω, norm 2 (∑ s ∈ range S,
        T.cond s (fun ω => (M (s+1) ω - M s ω)ᵀ * (M (s+1) ω - M s ω)) ω) ≤ b ^ 2) →
      (∀ ω, norm 2 (∑ s ∈ range S,
        T.cond s (fun ω => (M (s+1) ω - M s ω) * (M (s+1) ω - M s ω)ᵀ) ω) ≤ b ^ 2) →
      T.moment (4*r) (fun ω => norm 4 (M S ω)) ≤ C * b := by
  obtain ⟨C,hC,h⟩ := matrix_square r hr hκ
  refine ⟨C * 2, by positivity, fun Ω _ T hT m n _ _ _ _ M hM h0 S b hb h1 h2 => ?_⟩
  refine (h Ω T hT m n M hM h0 S).trans ?_
  rw [mul_assoc]
  have hr0 : (0:ℝ) < r := Nat.cast_pos.2 (by omega)
  refine mul_le_mul_of_nonneg_left (Tree.moment_le_of_le (by positivity) (fun ω => ?_)
    (by positivity)) hC
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  linarith [h1 ω, h2 ω, sq_nonneg b, show (2 * b) ^ 2 = 4 * b ^ 2 by ring]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
