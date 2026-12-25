module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Create.Block

/-! A new tensor on the side opposite to the observation, positive/creation.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix

variable {E A X Y τ : Type} [Fintype E] [Fintype A] [Fintype X] [Fintype Y] [Fintype τ]
  [DecidableEq τ]

/-- The kernel `H (i,x) (a,y) = K i a * (G i Q_t) x y` with `t` the label of `a`. -/
def insertOther (K : Matrix E A ℝ) (G : E → Matrix X Y ℝ) (ta : A → τ) (ty : Y → τ) :
    Matrix (E × X) (A × Y) ℝ :=
  Matrix.of fun p q => K p.1 q.1 * if ty q.2 = ta q.1 then G p.1 p.2 q.2 else 0

/-- The square of a weighted product in terms of the two Gram matrices. -/
theorem sum_sq_gram (w : Y → ℝ) (U V : Matrix X Y ℝ) :
    ∑ x, ∑ x', (∑ y, w y * (U x y * V x' y)) ^ 2 =
      ∑ y, ∑ y', w y * w y' * ((Uᵀ * U) y y' * (Vᵀ * V) y y') := by
  have h (x x' : X) : (∑ y, w y * (U x y * V x' y)) ^ 2 =
      ∑ y, ∑ y', w y * w y' * ((U x y * U x y') * (V x' y * V x' y')) := by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
  simp only [h]
  calc
    _ = ∑ x, ∑ y, ∑ x', ∑ y', w y * w y' * ((U x y * U x y') * (V x' y * V x' y')) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ y, ∑ x, ∑ x', ∑ y', w y * w y' * ((U x y * U x y') * (V x' y * V x' y')) :=
      Finset.sum_comm
    _ = ∑ y, ∑ x, ∑ y', ∑ x', w y * w y' * ((U x y * U x y') * (V x' y * V x' y')) :=
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ y, ∑ y', ∑ x, ∑ x', w y * w y' * ((U x y * U x y') * (V x' y * V x' y')) :=
      Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by
      simp only [Matrix.mul_apply, transpose_apply]
      rw [Finset.sum_mul_sum]; simp only [Finset.mul_sum]

omit [Fintype E] [Fintype X] [Fintype τ] in
private theorem gram_other (K : Matrix E A ℝ) (G : E → Matrix X Y ℝ) (ta : A → τ) (ty : Y → τ)
    (i j : E) (x x' : X) :
    (insertOther K G ta ty * (insertOther K G ta ty)ᵀ) (i, x) (j, x') =
      ∑ y, (columnPart ta (ty y) K * (columnPart ta (ty y) K)ᵀ) i j * (G i x y * G j x' y) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : ty y = ta a
  · simp only [insertOther, transpose_apply, of_apply, columnPart_apply, h, ite_true]; ring
  · simp [insertOther, columnPart_apply, h, Ne.symm h]

variable [DecidableEq E] [DecidableEq A] [DecidableEq X] [DecidableEq Y]

/-- positive/creation.md (2), the observation on the side opposite to the new tensor. -/
theorem insert_other (K : Matrix E A ℝ) (G : E → Matrix X Y ℝ) (ta : A → τ) (ty : Y → τ)
    {B : ℝ} {Br : τ → ℝ} (hB : ∀ i, norm 4 (G i) ≤ B)
    (hr : ∀ i t, norm 4 (columnPart ty t (G i)) ≤ Br t) :
    norm 4 (insertOther K G ta ty) ^ 4 ≤
      B ^ 2 * ∑ t, norm 4 (columnPart ta t K) ^ 4 * Br t ^ 2 := by
  set T : τ → Matrix E E ℝ := fun t => columnPart ta t K * (columnPart ta t K)ᵀ with hT
  set M : E → Matrix Y Y ℝ := fun i => (G i)ᵀ * G i with hM
  have hTs (t : τ) (i j : E) : T t i j = T t j i := by
    simp only [hT, Matrix.mul_apply, transpose_apply, mul_comm]
  have hMs (i : E) (y y' : Y) : M i y y' = M i y' y := by
    simp only [hM, Matrix.mul_apply, transpose_apply, mul_comm]
  have hG (i : E) (t : τ) :
      ∑ y, ∑ y', (if ty y = t then M i y y' ^ 2 else 0) ≤ (Br t * B) ^ 2 := by
    have h1 : ∑ y, ∑ y', (if ty y = t then M i y y' ^ 2 else 0) =
        norm 2 ((columnPart ty t (G i))ᵀ * G i) ^ 2 := by
      rw [norm_two_sq, transpose_columnPart, rowPart_mul]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
      rw [rowPart_apply]; split_ifs <;> simp [hM]
    rw [h1]
    refine pow_le_pow_left₀ (norm_nonneg _ _) ((norm_two_mul_le _ _).trans ?_) 2
    rw [norm_transpose (by norm_num)]
    exact mul_le_mul (hr i t) (hB i) (norm_nonneg _ _) ((norm_nonneg _ _).trans (hr i t))
  have h1 : norm 4 (insertOther K G ta ty) ^ 4 = ∑ p : E × Y, ∑ q : E × Y,
      T (ty p.2) p.1 q.1 * T (ty q.2) p.1 q.1 * (M p.1 p.2 q.2 * M q.1 p.2 q.2) := by
    rw [norm_four_pow_row]
    simp only [Fintype.sum_prod_type, gram_other]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset Y))]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact sum_sq_gram (fun y => T (ty y) i j) (G i) (G j)
  have h2 : norm 4 (insertOther K G ta ty) ^ 4 ≤ ∑ p : E × Y, ∑ q : E × Y,
      T (ty p.2) p.1 q.1 ^ 2 * M p.1 p.2 q.2 ^ 2 := by
    rw [h1]
    refine sum_le_of_swap _ _ fun p q => ?_
    rw [hTs (ty q.2) q.1 p.1, hMs q.1 q.2 p.2]
    nlinarith [sq_nonneg (T (ty p.2) p.1 q.1 * M p.1 p.2 q.2 -
      T (ty q.2) p.1 q.1 * M q.1 p.2 q.2)]
  refine h2.trans ?_
  have h3 : ∑ p : E × Y, ∑ q : E × Y, T (ty p.2) p.1 q.1 ^ 2 * M p.1 p.2 q.2 ^ 2 =
      ∑ t, ∑ i, ∑ j, T t i j ^ 2 * ∑ y, ∑ y', (if ty y = t then M i y y' ^ 2 else 0) := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := (Finset.univ : Finset τ))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset Y)),
      Finset.sum_comm (s := (Finset.univ : Finset τ))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_label ty fun t y => ∑ y', T t i j ^ 2 * M i y y' ^ 2]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp [Finset.mul_sum]
  rw [h3, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  calc
    _ ≤ ∑ i, ∑ j, T t i j ^ 2 * (Br t * B) ^ 2 := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hG i t) (sq_nonneg _)
    _ = _ := by
      rw [norm_four_pow_row]; simp only [← Finset.sum_mul]; ring

/-- positive/creation.md (2) with a common bound of the blocks. -/
theorem insert_other_max (K : Matrix E A ℝ) (G : E → Matrix X Y ℝ) (ta : A → τ) (ty : Y → τ)
    {B β : ℝ} (hB : ∀ i, norm 4 (G i) ≤ B)
    (hr : ∀ i t, norm 4 (columnPart ty t (G i)) ≤ β) :
    norm 4 (insertOther K G ta ty) ^ 4 ≤ norm 4 K ^ 4 * (B * β) ^ 2 := by
  refine (insert_other K G ta ty hB hr).trans ?_
  rw [← Finset.sum_mul]
  calc
    _ = (∑ t, norm 4 (columnPart ta t K) ^ 4) * (B * β) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_columnPart_four ta K) (sq_nonneg _)

/-- positive/creation.md (2) with the block norm of the new tensor alone. -/
theorem insert_other_sum (K : Matrix E A ℝ) (G : E → Matrix X Y ℝ) (ta : A → τ) (ty : Y → τ)
    {B : ℝ} (hB : ∀ i, norm 4 (G i) ≤ B) :
    norm 4 (insertOther K G ta ty) ^ 4 ≤ (∑ t, norm 4 (columnPart ta t K) ^ 4) * B ^ 4 := by
  refine (insert_other K G ta ty hB (Br := fun _ => B)
    fun i t => (norm_columnPart_le ty t (G i)).trans (hB i)).trans (le_of_eq ?_)
  rw [← Finset.sum_mul]; ring

/-- The insertion without labels. -/
theorem insert_other_free (K : Matrix E A ℝ) (G : E → Matrix X Y ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hB : ∀ i, norm 4 (G i) ≤ B) :
    norm 4 (Matrix.of fun (p : E × X) (q : A × Y) => K p.1 q.1 * G p.1 p.2 q.2) ≤
      norm 4 K * B := by
  have h := insert_other_sum K G (fun _ => ()) (fun _ => ()) hB
  have h1 : insertOther K G (fun _ => ()) (fun _ => ()) =
      Matrix.of fun (p : E × X) (q : A × Y) => K p.1 q.1 * G p.1 p.2 q.2 := by
    ext p q; simp [insertOther]
  simp only [h1, columnPart_eq_self (fun _ => rfl), Finset.univ_unique, Finset.sum_singleton,
    ← mul_pow] at h
  exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg (norm_nonneg _ _) hb) h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
