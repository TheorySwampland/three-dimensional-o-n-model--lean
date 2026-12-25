module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Triangle.Result

/-! A shrinking family of positive matrices is bounded by its dominating matrix,
positive/dominance.md (1), (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {p K : ℝ} {e : n → ℕ}

/-- The entries of a matrix between coordinates which last until the time `s`. The coordinate
`i` ends at the time `e i`. -/
def cut (e : n → ℕ) (s : ℕ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => if s ≤ e i ∧ s ≤ e j then A i j else 0

/-- The projection to the coordinates which last until the time `s`. -/
def stay (e : n → ℕ) (s : ℕ) : Matrix n n ℝ := diagonal fun i => if s ≤ e i then 1 else 0

theorem cut_eq (s : ℕ) (A : Matrix n n ℝ) : cut e s A = (stay e s)ᵀ * A * stay e s := by
  ext i j
  rw [stay, diagonal_transpose, mul_diagonal, diagonal_mul, cut, of_apply]
  by_cases hi : s ≤ e i <;> by_cases hj : s ≤ e j <;> simp [hi, hj]

theorem stay_mul_stay {s t : ℕ} (h : s ≤ t) : stay e s * stay e t = stay e t := by
  rw [stay, stay, diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : t ≤ e i
  · simp [hi, h.trans hi]
  · simp [hi]

omit [Fintype n] [DecidableEq n] in
theorem cut_eq_self {s : ℕ} {A : Matrix n n ℝ} (h : ∀ i j, A i j ≠ 0 → s ≤ e i ∧ s ≤ e j) :
    cut e s A = A := by
  ext i j
  rw [cut, of_apply]
  by_cases g : A i j = 0
  · rw [g, ite_self]
  · rw [ite_eq_left (h i j g)]

theorem cut_add (s : ℕ) (A B : Matrix n n ℝ) : cut e s (A + B) = cut e s A + cut e s B := by
  rw [cut_eq, cut_eq, cut_eq, Matrix.mul_add, Matrix.add_mul]

theorem cut_sub (s : ℕ) (A B : Matrix n n ℝ) : cut e s (A - B) = cut e s A - cut e s B := by
  rw [cut_eq, cut_eq, cut_eq, Matrix.mul_sub, Matrix.sub_mul]

theorem cut_sum (s : ℕ) (T : Finset ℕ) (A : ℕ → Matrix n n ℝ) :
    cut e s (∑ t ∈ T, A t) = ∑ t ∈ T, cut e s (A t) := by
  simp only [cut_eq, Matrix.mul_sum, Matrix.sum_mul]

/-- A square of a row restricted at an earlier time. -/
theorem cut_square {s t : ℕ} (h : s ≤ t) (X : Matrix n n ℝ) :
    cut e t ((X * stay e s)ᵀ * (X * stay e s)) = cut e t (Xᵀ * X) := by
  have h1 := stay_mul_stay (e := e) h
  have h2 : (stay e t)ᵀ * (stay e s)ᵀ = (stay e t)ᵀ := by rw [← transpose_mul, h1]
  rw [cut_eq, cut_eq, transpose_mul]
  calc _ = ((stay e t)ᵀ * (stay e s)ᵀ) * (Xᵀ * X) * (stay e s * stay e t) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, h2]

/-- The rows are completed one time after another. -/
theorem exists_row {D : ℕ → Matrix n n ℝ} {C : Matrix n n ℝ} {S : ℕ}
    (hD : ∀ t ≤ S, (D t).PosSemidef) (he : ∀ t ≤ S, ∀ i j, D t i j ≠ 0 → t ≤ e i ∧ t ≤ e j)
    (hC : C.PosSemidef)
    (h : ∀ s ≤ S, Below (cut e s (∑ t ∈ Finset.range (s+1), D t)) (cut e s C)) :
    ∀ T ≤ S + 1, ∃ X : ℕ → Matrix n n ℝ,
      (∀ t < T, (X t * stay e t)ᵀ * (X t * stay e t) = D t) ∧
      Below (∑ t ∈ Finset.range T, (X t)ᵀ * X t) C := by
  intro T
  induction T with
  | zero => exact fun _ => ⟨fun _ => 0, by simp, by simpa using below_zero hC⟩
  | succ T hT =>
    intro hS
    obtain ⟨X, hX, hB⟩ := hT (by omega)
    obtain ⟨W, hW, hWW⟩ := exists_root hB
    obtain ⟨R, hR, hRR⟩ := exists_root (hD T (by omega))
    have tW : Wᵀ = W := posSemidef_transpose hW
    have tR : Rᵀ = R := posSemidef_transpose hR
    have h1 : (W * stay e T)ᵀ * (W * stay e T) =
        cut e T C - ∑ t ∈ Finset.range T, cut e T (D t) := by
      calc _ = cut e T (W * W) := by
            rw [cut_eq, transpose_mul, tW]; simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [hWW, cut_sub, cut_sum]
          congr 1
          refine Finset.sum_congr rfl fun t ht => ?_
          have ht := Finset.mem_range.mp ht
          rw [← hX t ht, cut_square ht.le]
    have h2 : Below (Rᵀ * R) ((W * stay e T)ᵀ * (W * stay e T)) := by
      have g := h T (by omega)
      rw [h1, tR, hRR]
      rw [cut_sum, Finset.sum_range_succ, cut_eq_self (he T (by omega))] at g
      rw [Below] at g ⊢
      rwa [sub_sub]
    obtain ⟨L, hL, hRL⟩ := exists_factor h2
    refine ⟨Function.update X T (L * W), fun t ht => ?_, ?_⟩
    · rcases (Nat.lt_succ_iff.mp ht).eq_or_lt with rfl | g
      · rw [Function.update_self, Matrix.mul_assoc, ← hRL, tR, hRR]
      · rw [Function.update_of_ne g.ne, hX t g]
    · rw [Finset.sum_range_succ, Function.update_self]
      have h3 : ∑ t ∈ Finset.range T, (Function.update X T (L * W) t)ᵀ *
          Function.update X T (L * W) t = ∑ t ∈ Finset.range T, (X t)ᵀ * X t :=
        Finset.sum_congr rfl fun t ht => by
          rw [Function.update_of_ne (Finset.mem_range.mp ht).ne]
      have h4 : Below ((L * W)ᵀ * (L * W)) (W * W) := by
        have g := hL.conj W
        rw [Matrix.mul_one, tW] at g
        rw [transpose_mul, tW]
        simpa only [Matrix.mul_assoc] using g
      have h5 := (Below.refl (∑ t ∈ Finset.range T, (X t)ᵀ * X t)).add h4
      rwa [hWW, add_sub_cancel, ← h3] at h5

/-- The rows of all times in one matrix. -/
def stack (T : ℕ) (X : ℕ → Matrix n n ℝ) : Matrix (Fin T × n) n ℝ :=
  Matrix.of fun q i => X q.1 q.2 i

omit [DecidableEq n] in
theorem stack_mul (T : ℕ) (X : ℕ → Matrix n n ℝ) :
    (stack T X)ᵀ * stack T X = ∑ t ∈ Finset.range T, (X t)ᵀ * X t := by
  ext i j
  rw [Matrix.sum_apply, Finset.sum_range, Matrix.mul_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun t _ => by rw [Matrix.mul_apply]; rfl

theorem mask_stack (T : ℕ) (X : ℕ → Matrix n n ℝ) :
    mask (fun (q : Fin T × n) i => (q.1 : ℕ) ≤ e i) (stack T X) =
      stack T fun t => X t * stay e t := by
  ext q i
  have h0 : stack T (fun t => X t * stay e t) q i =
      X q.1 q.2 i * if (q.1 : ℕ) ≤ e i then 1 else 0 := by
    rw [stack, of_apply, stay, mul_diagonal]
  rw [h0]
  by_cases h : (q.1 : ℕ) ≤ e i
  · rw [mask_of_pos (r := fun (q : Fin T × n) i => (q.1 : ℕ) ≤ e i) _ h, ite_eq_left h,
      mul_one, stack, of_apply]
  · rw [mask_of_neg (r := fun (q : Fin T × n) i => (q.1 : ℕ) ≤ e i) _ h, ite_eq_right h,
      mul_zero]

/-- A sum of shrinking positive matrices is bounded by its dominating matrix. -/
theorem norm_sum_le_of_cut (hp : 1 ≤ p) (hK : Triangular (2*p) K) {D : ℕ → Matrix n n ℝ}
    {C : Matrix n n ℝ} {S : ℕ} (hD : ∀ t ≤ S, (D t).PosSemidef)
    (he : ∀ t ≤ S, ∀ i j, D t i j ≠ 0 → t ≤ e i ∧ t ≤ e j) (hC : C.PosSemidef)
    (h : ∀ s ≤ S, Below (cut e s (∑ t ∈ Finset.range (s+1), D t)) (cut e s C)) :
    norm p (∑ t ∈ Finset.range (S+1), D t) ≤ K^2 * norm p C := by
  obtain ⟨X, hX, hB⟩ := exists_row hD he hC h (S+1) le_rfl
  have h1 : ∑ t ∈ Finset.range (S+1), D t =
      (mask (fun (q : Fin (S+1) × n) i => (q.1 : ℕ) ≤ e i) (stack (S+1) X))ᵀ *
        mask (fun (q : Fin (S+1) × n) i => (q.1 : ℕ) ≤ e i) (stack (S+1) X) := by
    rw [mask_stack, stack_mul]
    exact Finset.sum_congr rfl fun t ht => (hX t (Finset.mem_range.mp ht)).symm
  have hr : Nested fun (q : Fin (S+1) × n) i => (q.1 : ℕ) ≤ e i :=
    (nested_le (fun q : Fin (S+1) × n => (q.1 : ℕ)) e).transpose
  rw [h1, norm_transpose_mul_self hp]
  refine (pow_le_pow_left₀ (norm_nonneg _ _) (hK.2 hr (stack (S+1) X)) 2).trans ?_
  rw [mul_pow, ← norm_transpose_mul_self hp, stack_mul]
  exact mul_le_mul_of_nonneg_left (norm_mono hp (stack_mul (S+1) X ▸
    posSemidef_transpose_mul (stack (S+1) X)) hB) (sq_nonneg K)

/-- The form of the page, with intermediate matrices between the sums and the bound. -/
theorem norm_sum_le_of_between (hp : 1 ≤ p) (hK : Triangular (2*p) K) {D H : ℕ → Matrix n n ℝ}
    {C : Matrix n n ℝ} {S : ℕ} (hD : ∀ t ≤ S, (D t).PosSemidef)
    (he : ∀ t ≤ S, ∀ i j, D t i j ≠ 0 → t ≤ e i ∧ t ≤ e j) (hC : C.PosSemidef)
    (h : ∀ s ≤ S, (cut e s (H s - ∑ t ∈ Finset.range (s+1), D t)).PosSemidef)
    (h' : ∀ s ≤ S, Below (cut e s (H s)) (cut e s C)) :
    norm p (∑ t ∈ Finset.range (S+1), D t) ≤ K^2 * norm p C :=
  norm_sum_le_of_cut hp hK hD he hC fun s hs => Below.trans
    (by have g := h s hs; rwa [cut_sub] at g) (h' s hs)

theorem norm_four_sum_le {D H : ℕ → Matrix n n ℝ} {C : Matrix n n ℝ} {S : ℕ}
    (hD : ∀ t ≤ S, (D t).PosSemidef) (he : ∀ t ≤ S, ∀ i j, D t i j ≠ 0 → t ≤ e i ∧ t ≤ e j)
    (hC : C.PosSemidef)
    (h : ∀ s ≤ S, (cut e s (H s - ∑ t ∈ Finset.range (s+1), D t)).PosSemidef)
    (h' : ∀ s ≤ S, Below (cut e s (H s)) (cut e s C)) :
    norm 4 (∑ t ∈ Finset.range (S+1), D t) ≤ 8 * norm 4 C := by
  have hK : Triangular (2*4) (2*√2) := by
    rw [show (2*4 : ℝ) = 8 by norm_num]; exact triangular_eight
  refine (norm_sum_le_of_between (by norm_num) hK hD he hC h h').trans_eq ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  norm_num

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
