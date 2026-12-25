module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Create.Block

/-! Two new tensors inserted at the same time, positive/creation.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix

variable {E ι : Type} [Fintype E] [Fintype ι]

/-- The square root of the absolute row sum of the Gram matrix. -/
def rowWeight (w : Matrix E ι ℝ) (i : E) : ℝ := √(∑ j, |w i ⬝ᵥ w j|)

theorem eq_zero_of_rowWeight (w : Matrix E ι ℝ) {i : E} (h : rowWeight w i = 0) : w i = 0 := by
  have h0 : ∑ j, |w i ⬝ᵥ w j| = 0 := by
    rwa [rowWeight, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp h0 i
    (Finset.mem_univ i)
  exact dotProduct_self_eq_zero.mp (abs_eq_zero.mp h1)

/-- The Schur test for normalized rows. -/
theorem sum_normalized_le (w : Matrix E ι ℝ) (g : E → ℝ) :
    ∑ a, (∑ i, w i a / rowWeight w i * g i) ^ 2 ≤ ∑ i, g i ^ 2 := by
  set u : E → ℝ := fun i => g i / rowWeight w i with hu
  have h1 : ∑ a, (∑ i, w i a / rowWeight w i * g i) ^ 2 =
      ∑ i, ∑ j, u i * u j * (w i ⬝ᵥ w j) := by
    have h (a : ι) : (∑ i, w i a / rowWeight w i * g i) ^ 2 =
        ∑ i, ∑ j, u i * u j * (w i a * w j a) := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        simp only [hu]; ring
    simp only [h, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [h1]
  refine (sum_le_of_swap _ (fun i j => u i ^ 2 * |w i ⬝ᵥ w j|) fun i j => ?_).trans ?_
  · rw [dotProduct_comm (w j) (w i)]
    have h2 : 2 * (u i * u j * (w i ⬝ᵥ w j)) ≤ 2 * (|u i| * |u j| * |w i ⬝ᵥ w j|) := by
      rw [← abs_mul, ← abs_mul]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two
    rw [← sq_abs (u i), ← sq_abs (u j)]
    nlinarith [mul_nonneg (sq_nonneg (|u i| - |u j|)) (abs_nonneg (w i ⬝ᵥ w j))]
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum, ← Real.sq_sqrt (Finset.sum_nonneg fun j _ => abs_nonneg (w i ⬝ᵥ w j)),
      ← mul_pow]
    change (g i / rowWeight w i * rowWeight w i) ^ 2 ≤ _
    by_cases h : rowWeight w i = 0
    · rw [h, mul_zero, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [div_mul_cancel₀ _ h]

variable {A Λ X Y τ : Type} [Fintype A] [Fintype Λ] [Fintype X] [Fintype Y] [DecidableEq E]
  [DecidableEq A] [DecidableEq Λ] [DecidableEq X] [DecidableEq Y] [DecidableEq τ]

/-- The rows `k i ⊗ l i`. -/
def rowProduct (K : Matrix E A ℝ) (L : Matrix E Λ ℝ) : Matrix E (A × Λ) ℝ :=
  Matrix.of fun i p => K i p.1 * L i p.2

omit [Fintype E] [DecidableEq E] [DecidableEq A] [DecidableEq Λ] in
theorem rowProduct_dot (K : Matrix E A ℝ) (L : Matrix E Λ ℝ) (i j : E) :
    rowProduct K L i ⬝ᵥ rowProduct K L j = (K * Kᵀ) i j * (L * Lᵀ) i j := by
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, rowProduct, of_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by ring

theorem sum_rowWeight_le (K : Matrix E A ℝ) (L : Matrix E Λ ℝ) :
    ∑ i, rowWeight (rowProduct K L) i ^ 2 ≤ norm 4 K ^ 2 * norm 4 L ^ 2 := by
  have h (i : E) : rowWeight (rowProduct K L) i ^ 2 =
      ∑ j, |(K * Kᵀ) i j| * |(L * Lᵀ) i j| := by
    rw [rowWeight, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    simp only [rowProduct_dot, abs_mul]
  simp only [h]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (E × E))
    (fun p => |(K * Kᵀ) p.1 p.2|) fun p => |(L * Lᵀ) p.1 p.2|
  simp only [Fintype.sum_prod_type, sq_abs] at h1
  rw [mul_pow, ← pow_mul, ← pow_mul, norm_four_pow_row, norm_four_pow_row]
  exact h1

/-- The family `Z s (a,l,x) y = ∑ K i a * L i l * (P_t G i) x y` over the times at most `s`,
with `t` the label of `a`. -/
def insertTwo (K : Matrix E A ℝ) (L : Matrix E Λ ℝ) (G : E → Matrix X Y ℝ) (ta : A → τ)
    (tx : X → τ) (time : E → ℕ) (s : ℕ) : Matrix (A × Λ × X) Y ℝ :=
  Matrix.of fun p y => ∑ i with time i ≤ s,
    K i p.1 * L i p.2.1 * if tx p.2.2 = ta p.1 then G i p.2.2 y else 0

/-- The contraction with the normalized rows. -/
def normalized (K : Matrix E A ℝ) (L : Matrix E Λ ℝ) (ta : A → τ) (tx : X → τ) :
    Matrix (E × X) (A × Λ × X) ℝ :=
  Matrix.of fun p q => if q.2.2 = p.2 then
    rowProduct (columnPart ta (tx p.2) K) L p.1 (q.1, q.2.1) /
      rowWeight (rowProduct (columnPart ta (tx p.2) K) L) p.1 else 0

theorem top_normalized_le (K : Matrix E A ℝ) (L : Matrix E Λ ℝ) (ta : A → τ) (tx : X → τ) :
    top (normalized K L ta tx) ≤ 1 := by
  rw [← top_transpose]
  refine top_le_of_form zero_le_one _ fun g => ?_
  have h1 (a : A) (l : Λ) (x : X) : ((normalized K L ta tx)ᵀ *ᵥ g) (a, l, x) =
      ∑ i, rowProduct (columnPart ta (tx x) K) L i (a, l) /
        rowWeight (rowProduct (columnPart ta (tx x) K) L) i * g (i, x) := by
    simp only [mulVec, dotProduct, normalized, of_apply, transpose_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => by simp
  calc
    _ = ∑ x, ∑ p : A × Λ, (∑ i, rowProduct (columnPart ta (tx x) K) L i p /
        rowWeight (rowProduct (columnPart ta (tx x) K) L) i * g (i, x)) ^ 2 := by
      simp only [dotProduct, Fintype.sum_prod_type, h1, ← sq]
      rw [Finset.sum_comm (s := (Finset.univ : Finset X))]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ ≤ ∑ x, ∑ i, g (i, x) ^ 2 := Finset.sum_le_sum fun x _ => sum_normalized_le _ _
    _ = _ := by
      rw [one_pow, one_mul, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
      simp only [sq]

variable [Fintype τ]

/-- positive/creation.md (5), two new tensors at the same time. -/
theorem insert_two (K : Matrix E A ℝ) (L : Matrix E Λ ℝ) (G : E → Matrix X Y ℝ) (ta : A → τ)
    (tx : X → τ) (time : E → ℕ) {Bl : τ → ℝ}
    (hl : ∀ i t, norm 4 (rowPart tx t (G i)) ≤ Bl t) :
    Cost (insertTwo K L G ta tx time)
      (norm 4 L * √(∑ t, norm 4 (columnPart ta t K) ^ 2 * Bl t ^ 2)) := by
  set b : τ → E → ℝ := fun t => rowWeight (rowProduct (columnPart ta t K) L) with hb
  set V : Matrix (E × X) Y ℝ := Matrix.of fun p y => b (tx p.2) p.1 * G p.1 p.2 y with hV
  refine ⟨E × X, inferInstance, fun p => time p.1, normalized K L ta tx, V, fun s => ?_, ?_⟩
  · ext ⟨a, l, x⟩ y
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [insertTwo, normalized, early, hV, transpose_apply, of_apply, Finset.sum_filter,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hs : time i ≤ s
    · have h1 : rowProduct (columnPart ta (tx x) K) L i (a, l) / b (tx x) i * b (tx x) i =
          rowProduct (columnPart ta (tx x) K) L i (a, l) := by
        by_cases h0 : b (tx x) i = 0
        · rw [h0, mul_zero, eq_zero_of_rowWeight _ h0]; rfl
        · exact div_mul_cancel₀ _ h0
      simp only [hs, ite_true]
      rw [← mul_assoc]
      change _ = rowProduct (columnPart ta (tx x) K) L i (a, l) / b (tx x) i * b (tx x) i * _
      rw [h1]
      by_cases ht : tx x = ta a
      · simp [rowProduct, columnPart_apply, ht]
      · simp [rowProduct, columnPart_apply, ht, Ne.symm ht]
    · simp [hs]
  · have h1 := norm_sq_le_of_gram V (fun p : E × τ => b p.2 p.1 • rowPart tx p.2 (G p.1)) (by
      ext y y'
      simp only [Matrix.mul_apply, Matrix.sum_apply, transpose_apply, Fintype.sum_prod_type,
        hV, of_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_label tx fun t x => b t i * G i x y * (b t i * G i x y')]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
      rw [rowPart_apply, rowPart_apply]; split_ifs <;> simp)
    have h2 : norm 4 V ^ 2 ≤
        norm 4 L ^ 2 * ∑ t, norm 4 (columnPart ta t K) ^ 2 * Bl t ^ 2 := by
      refine h1.trans ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ => ?_
      calc
        _ ≤ ∑ i, b t i ^ 2 * Bl t ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [norm_smul (by norm_num), mul_pow, sq_abs]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _ _) (hl _ _) 2) (sq_nonneg _)
        _ ≤ norm 4 (columnPart ta t K) ^ 2 * norm 4 L ^ 2 * Bl t ^ 2 := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (sum_rowWeight_le _ L) (sq_nonneg _)
        _ = _ := by ring
    have h3 : norm 4 V ≤
        norm 4 L * √(∑ t, norm 4 (columnPart ta t K) ^ 2 * Bl t ^ 2) := by
      refine le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (norm_nonneg _ _) (Real.sqrt_nonneg _)) ?_
      rwa [mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ 1 * norm 4 V := mul_le_mul_of_nonneg_right (top_normalized_le K L ta tx)
        (norm_nonneg _ _)
      _ ≤ _ := by rw [one_mul]; exact h3

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
