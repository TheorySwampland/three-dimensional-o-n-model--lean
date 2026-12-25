module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Bessel

/-! Successive removal of the directions above a threshold along a sequence of
symmetric matrices, slow/far.md, the choice of the columns and the removal of the rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset
open Schatten (Bessel bessel_of_orthogonal eigenvector eigenvector_dot mulVec_eigenvector
  sum_eigenvector dotProduct_self_nonneg')

variable {n : Type} [Fintype n]


theorem dot_mulVec_comm {P : Matrix n n ℝ} (hP : Pᵀ = P) (x y : n → ℝ) : x ⬝ᵥ P *ᵥ y = (P *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hP]

theorem sum_vecMulVec_mulVec {ι : Type} [Fintype ι] (u : ι → n → ℝ) (y : n → ℝ) :
    (∑ c, vecMulVec (u c) (u c)) *ᵥ y = ∑ c, (u c ⬝ᵥ y) • u c := by
  rw [sum_mulVec]
  exact sum_congr rfl fun c _ => by rw [vecMulVec_mulVec]; ext i; simp [mul_comm]

variable [DecidableEq n]

open scoped Classical in
/-- The eigenvectors above a threshold, the others replaced by zero. -/
def large (T : Matrix n n ℝ) (θ : ℝ) (c : n) : n → ℝ :=
  if h : T.IsHermitian then if θ ≤ h.eigenvalues c then eigenvector h c else 0 else 0

/-- The span of the directions removed before the step `k`. -/
def peel (S : ℕ → Matrix n n ℝ) (θ : ℝ) : ℕ → Matrix n n ℝ
  | 0 => 0
  | k+1 => peel S θ k + ∑ c, vecMulVec (large ((1 - peel S θ k) * S k * (1 - peel S θ k)) θ c)
      (large ((1 - peel S θ k) * S k * (1 - peel S θ k)) θ c)

/-- The directions removed at the step `k`. -/
def pick (S : ℕ → Matrix n n ℝ) (θ : ℝ) (k : ℕ) (c : n) : n → ℝ :=
  large ((1 - peel S θ k) * S k * (1 - peel S θ k)) θ c

variable {S S' : ℕ → Matrix n n ℝ} {T P : Matrix n n ℝ} {θ : ℝ} {k l : ℕ}

theorem peel_succ : peel S θ (k+1) =
    peel S θ k + ∑ c, vecMulVec (pick S θ k c) (pick S θ k c) := rfl

theorem peel_congr (h : ∀ j < k, S j = S' j) : peel S θ k = peel S' θ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [peel, peel, ih fun j hj => h j (hj.trans k.lt_succ_self), h k k.lt_succ_self]

theorem pick_congr (h : ∀ j ≤ k, S j = S' j) (c : n) : pick S θ k c = pick S' θ k c := by
  rw [pick, pick, peel_congr fun j hj => h j hj.le, h k le_rfl]

/-- A symmetric projection. -/
def Proj (P : Matrix n n ℝ) : Prop := Pᵀ = P ∧ P * P = P

theorem large_eq (hT : T.IsHermitian) (c : n) :
    large T θ c = if θ ≤ hT.eigenvalues c then eigenvector hT c else 0 := by
  rw [large, dite_eq_left hT]

theorem large_dot (hT : T.IsHermitian) {c d : n} (h : c ≠ d) :
    large T θ c ⬝ᵥ large T θ d = 0 := by
  rw [large_eq hT, large_eq hT]
  split_ifs <;> simp [eigenvector_dot, h]

theorem large_self (hT : T.IsHermitian) (c : n) :
    large T θ c = 0 ∨ large T θ c ⬝ᵥ large T θ c = 1 ∧ ∃ t, θ ≤ t ∧
      T *ᵥ large T θ c = t • large T θ c := by
  rw [large_eq hT]
  split_ifs with h
  · exact .inr ⟨by simp [eigenvector_dot], _, h, mulVec_eigenvector hT c⟩
  · exact .inl rfl

/-- The form is below the threshold on the vectors orthogonal to the large ones. -/
theorem form_le (hT : T.IsHermitian) {y : n → ℝ} (h : ∀ c, large T θ c ⬝ᵥ y = 0) :
    y ⬝ᵥ T *ᵥ y ≤ θ * (y ⬝ᵥ y) := by
  have h1 : y = ∑ c, (eigenvector hT c ⬝ᵥ y) • eigenvector hT c := by
    rw [← sum_vecMulVec_mulVec, sum_eigenvector, one_mulVec]
  have h2 : y ⬝ᵥ y = ∑ c, (eigenvector hT c ⬝ᵥ y)^2 := by
    conv_lhs => rw [h1, sum_dotProduct]
    refine sum_congr rfl fun c _ => ?_
    rw [← h1, smul_dotProduct, smul_eq_mul, sq]
  have h3 : y ⬝ᵥ T *ᵥ y = ∑ c, hT.eigenvalues c * (eigenvector hT c ⬝ᵥ y)^2 := by
    have : T *ᵥ y = ∑ c, (eigenvector hT c ⬝ᵥ y) • hT.eigenvalues c • eigenvector hT c := by
      conv_lhs => rw [h1, mulVec_sum]
      exact sum_congr rfl fun c _ => by rw [mulVec_smul, mulVec_eigenvector]
    rw [this, dotProduct_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [dotProduct_smul, dotProduct_smul, dotProduct_comm y, smul_eq_mul, smul_eq_mul]; ring
  rw [h2, h3, mul_sum]
  refine sum_le_sum fun c _ => ?_
  by_cases hc : θ ≤ hT.eigenvalues c
  · have := h c
    rw [large_eq hT, ite_eq_left hc] at this
    simp [this]
  · exact mul_le_mul_of_nonneg_right (not_le.mp hc).le (sq_nonneg _)

section Step

variable {A : Matrix n n ℝ} (hP : Proj P) (hA : Aᵀ = A) (hθ : 0 < θ)

include hP hA

theorem comp_hermitian : ((1-P) * A * (1-P)).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  simp only [transpose_mul, transpose_sub, transpose_one, hP.1, hA, Matrix.mul_assoc]

include hθ

theorem mulVec_large (c : n) : P *ᵥ large ((1-P) * A * (1-P)) θ c = 0 := by
  obtain h | ⟨-,t,ht,h⟩ := large_self (θ := θ) (comp_hermitian hP hA) c
  · rw [h, mulVec_zero]
  · have h1 : P * ((1-P) * A * (1-P)) = 0 := by
      have : P * (1-P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP.2, sub_self]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, this, Matrix.zero_mul, Matrix.zero_mul]
    have h2 := congrArg (P *ᵥ ·) h
    simp only [mulVec_mulVec, h1, zero_mulVec, mulVec_smul] at h2
    exact (smul_eq_zero.mp h2.symm).resolve_left (hθ.trans_le ht).ne'

theorem form_large (c : n) : large ((1-P) * A * (1-P)) θ c = 0 ∨
    large ((1-P) * A * (1-P)) θ c ⬝ᵥ large ((1-P) * A * (1-P)) θ c = 1 ∧
      θ ≤ large ((1-P) * A * (1-P)) θ c ⬝ᵥ A *ᵥ large ((1-P) * A * (1-P)) θ c := by
  obtain h | ⟨h1,t,ht,h⟩ := large_self (θ := θ) (comp_hermitian hP hA) c
  · exact .inl h
  · refine .inr ⟨h1, ?_⟩
    have h0 := mulVec_large hP hA hθ c
    set u := large ((1-P) * A * (1-P)) θ c
    have h2 : (1-P) *ᵥ u = u := by rw [sub_mulVec, one_mulVec, h0, sub_zero]
    have h3 : u ⬝ᵥ ((1-P) * A * (1-P)) *ᵥ u = u ⬝ᵥ A *ᵥ u := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, h2, dot_mulVec_comm, h2]
      rw [transpose_sub, transpose_one, hP.1]
    rw [← h3, h, dotProduct_smul, h1, smul_eq_mul, mul_one]
    exact ht

end Step

section Sequence

variable (hS : ∀ j, (S j)ᵀ = S j) (hθ : 0 < θ)

include hS hθ

theorem peel_step (k : ℕ) (h : Proj (peel S θ k)) : Proj (peel S θ (k+1)) ∧
    peel S θ (k+1) * peel S θ k = peel S θ k ∧
      ∀ c, peel S θ (k+1) *ᵥ pick S θ k c = pick S θ k c := by
  have h0 (c : n) : peel S θ k *ᵥ pick S θ k c = 0 := mulVec_large h (hS k) hθ c
  have h1 (c : n) : peel S θ (k+1) *ᵥ pick S θ k c = pick S θ k c := by
    rw [peel_succ, add_mulVec, h0, zero_add, sum_vecMulVec_mulVec, sum_eq_single c]
    · obtain h' | h' := form_large h (hS k) hθ c
      · rw [pick, h', smul_zero]
      · rw [pick, h'.1, one_smul]
    · intro d _ hd
      rw [pick, pick, large_dot (comp_hermitian h (hS k)) hd, zero_smul]
    · simp
  have h2 : (peel S θ (k+1))ᵀ = peel S θ (k+1) := by
    rw [peel_succ, transpose_add, h.1, transpose_sum]
    simp only [transpose_vecMulVec]
  have h3 : peel S θ (k+1) * peel S θ k = peel S θ k := by
    rw [peel_succ, Matrix.add_mul, h.2, Matrix.sum_mul]
    simp only [vecMulVec_mul]
    have (c : n) : pick S θ k c ᵥ* peel S θ k = 0 := by
      rw [← mulVec_transpose, h.1, h0]
    simp [this]
  refine ⟨⟨h2,?_⟩,h3,h1⟩
  conv_lhs => enter [2]; rw [peel_succ]
  rw [Matrix.mul_add, h3, Matrix.mul_sum]
  simp only [mul_vecMulVec, h1]
  rw [← peel_succ]

theorem peel_proj (k : ℕ) : Proj (peel S θ k) := by
  induction k with
  | zero => exact ⟨transpose_zero, Matrix.zero_mul _⟩
  | succ k ih => exact (peel_step hS hθ k ih).1

theorem peel_mul (h : l ≤ k) : peel S θ k * peel S θ l = peel S θ l := by
  induction k, h using Nat.le_induction with
  | base => exact (peel_proj hS hθ l).2
  | succ k _ ih =>
    rw [← ih, ← Matrix.mul_assoc, (peel_step hS hθ k (peel_proj hS hθ k)).2.1]

theorem peel_pick (h : l < k) (c : n) : peel S θ k *ᵥ pick S θ l c = pick S θ l c := by
  have h1 := (peel_step hS hθ l (peel_proj hS hθ l)).2.2 c
  conv_lhs => rw [← h1, mulVec_mulVec, peel_mul hS hθ h, h1]

theorem peel_pick_zero (h : k ≤ l) (c : n) : peel S θ k *ᵥ pick S θ l c = 0 := by
  have h0 : peel S θ l *ᵥ pick S θ l c = 0 := mulVec_large (peel_proj hS hθ l) (hS l) hθ c
  have h1 : peel S θ k * peel S θ l = peel S θ k := by
    have := congrArg transpose (peel_mul hS hθ h)
    rwa [transpose_mul, (peel_proj hS hθ k).1, (peel_proj hS hθ l).1] at this
  rw [← h1, ← mulVec_mulVec, h0, mulVec_zero]

theorem pick_self (k : ℕ) (c : n) : pick S θ k c = 0 ∨
    pick S θ k c ⬝ᵥ pick S θ k c = 1 ∧ θ ≤ pick S θ k c ⬝ᵥ S k *ᵥ pick S θ k c :=
  form_large (peel_proj hS hθ k) (hS k) hθ c

theorem pick_dot {c d : n} (h : (k,c) ≠ (l,d)) : pick S θ k c ⬝ᵥ pick S θ l d = 0 := by
  wlog hkl : k ≤ l generalizing k l c d
  · rw [dotProduct_comm]; exact this h.symm (not_le.mp hkl).le
  obtain rfl | hkl := hkl.eq_or_lt
  · exact large_dot (comp_hermitian (peel_proj hS hθ k) (hS k)) fun h' => h (by rw [h'])
  · rw [← peel_pick hS hθ hkl c, ← dot_mulVec_comm (peel_proj hS hθ l).1,
      peel_pick_zero hS hθ le_rfl, dotProduct_zero]

/-- After the step `k` the form `S k` is below the threshold on the remaining space. -/
theorem form_peel {y : n → ℝ} (h : peel S θ (k+1) *ᵥ y = 0) :
    y ⬝ᵥ S k *ᵥ y ≤ θ * (y ⬝ᵥ y) := by
  have hP := peel_proj hS hθ k
  have h1 (c : n) : pick S θ k c ⬝ᵥ y = 0 := by
    rw [← peel_pick hS hθ k.lt_succ_self c, ← dot_mulVec_comm (peel_proj hS hθ (k+1)).1, h,
      dotProduct_zero]
  have h2 : peel S θ k *ᵥ y = 0 := by
    have h3 : peel S θ k * peel S θ (k+1) = peel S θ k := by
      have := congrArg transpose (peel_mul hS hθ k.le_succ)
      rwa [transpose_mul, hP.1, (peel_proj hS hθ (k+1)).1] at this
    rw [← h3, ← mulVec_mulVec, h, mulVec_zero]
  have h3 := form_le (comp_hermitian hP (hS k)) h1
  have h4 : (1 - peel S θ k) *ᵥ y = y := by rw [sub_mulVec, one_mulVec, h2, sub_zero]
  rwa [← mulVec_mulVec, ← mulVec_mulVec, h4, dot_mulVec_comm, h4] at h3
  rw [transpose_sub, transpose_one, hP.1]

end Sequence

theorem peel_eq (k : ℕ) : peel S θ k =
    ∑ j ∈ range k, ∑ c, vecMulVec (pick S θ j c) (pick S θ j c) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sum_range_succ, ← ih, peel_succ]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
