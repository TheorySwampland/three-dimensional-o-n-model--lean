module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Create.Block

/-! A new tensor on the side of the observation, positive/creation.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix

variable {E A X Y τ : Type}

/-- The kernel `H (i,a,x) y = K i a * (P_t G i) x y` with `t` the label of `a`. -/
def insertSame [DecidableEq τ] (K : Matrix E A ℝ) (G : E → Matrix X Y ℝ) (ta : A → τ)
    (tx : X → τ) : Matrix (E × A × X) Y ℝ :=
  Matrix.of fun p y => K p.1 p.2.1 * if tx p.2.2 = ta p.2.1 then G p.1 p.2.2 y else 0

variable [Fintype E] [Fintype A] [Fintype X] [Fintype Y] [Fintype τ]
  [DecidableEq A] [DecidableEq Y] [DecidableEq τ]

/-- positive/creation.md (3), the observation on the side of the new tensor. -/
theorem insert_same (K : Matrix E A ℝ) (G : E → Matrix X Y ℝ) (ta : A → τ) (tx : X → τ)
    {Bl : τ → ℝ} (hl : ∀ i t, norm 4 (rowPart tx t (G i)) ≤ Bl t) :
    norm 4 (insertSame K G ta tx) ^ 2 ≤ ∑ t, norm 2 (columnPart ta t K) ^ 2 * Bl t ^ 2 := by
  have h := norm_sq_le_of_gram (insertSame K G ta tx)
    (fun p : E × A => K p.1 p.2 • rowPart tx (ta p.2) (G p.1)) (by
      ext y y'
      simp only [Matrix.mul_apply, Matrix.sum_apply, transpose_apply, Fintype.sum_prod_type,
        insertSame, rowPart, of_apply, Matrix.smul_apply, smul_eq_mul])
  refine h.trans ?_
  calc
    _ ≤ ∑ p : E × A, K p.1 p.2 ^ 2 * Bl (ta p.2) ^ 2 := Finset.sum_le_sum fun p _ => by
      rw [norm_smul (by norm_num), mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _ _) (hl _ _) 2) (sq_nonneg _)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [norm_two_sq, Finset.sum_mul]
      rw [Finset.sum_comm (s := (Finset.univ : Finset τ))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_label ta fun t a => K i a ^ 2 * Bl t ^ 2]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ => ?_
      rw [columnPart_apply]; split_ifs <;> simp

/-- positive/creation.md (3), the first consequence. -/
theorem insert_same_max (K : Matrix E A ℝ) (G : E → Matrix X Y ℝ) (ta : A → τ) (tx : X → τ)
    {β : ℝ} (hl : ∀ i t, norm 4 (rowPart tx t (G i)) ≤ β) :
    norm 4 (insertSame K G ta tx) ^ 2 ≤ norm 2 K ^ 2 * β ^ 2 := by
  refine (insert_same K G ta tx hl).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, sum_columnPart_two]

omit [DecidableEq τ] in
/-- The Hölder inequality with a common bound of one factor. -/
theorem sum_sq_mul_sq_le (d b : τ → ℝ) {δ : ℝ} (hd : ∀ t, d t ^ 2 ≤ δ ^ 2) :
    (∑ t, d t ^ 2 * b t ^ 2) ^ 4 ≤ (∑ t, d t ^ 2) ^ 3 * δ ^ 2 * ∑ t, b t ^ 8 := by
  have hD : 0 ≤ ∑ t, d t ^ 2 := Finset.sum_nonneg fun t _ => sq_nonneg _
  have h1 : (∑ t, d t ^ 2 * b t ^ 2) ^ 2 ≤ (∑ t, d t ^ 2) * ∑ t, d t ^ 2 * b t ^ 4 := by
    refine (le_of_eq ?_).trans ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d
      fun t => d t * b t ^ 2).trans (le_of_eq ?_))
    · congr 1; exact Finset.sum_congr rfl fun t _ => by ring
    · congr 1; exact Finset.sum_congr rfl fun t _ => by ring
  have h2 : (∑ t, d t ^ 2 * b t ^ 4) ^ 2 ≤ (∑ t, d t ^ 2) * ∑ t, d t ^ 2 * b t ^ 8 := by
    refine (le_of_eq ?_).trans ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d
      fun t => d t * b t ^ 4).trans (le_of_eq ?_))
    · congr 1; exact Finset.sum_congr rfl fun t _ => by ring
    · congr 1; exact Finset.sum_congr rfl fun t _ => by ring
  have h3 : ∑ t, d t ^ 2 * b t ^ 8 ≤ δ ^ 2 * ∑ t, b t ^ 8 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hd t)
      ((by decide : Even 8).pow_nonneg _)
  calc
    _ = ((∑ t, d t ^ 2 * b t ^ 2) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ t, d t ^ 2) * ∑ t, d t ^ 2 * b t ^ 4) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (∑ t, d t ^ 2) ^ 2 * (∑ t, d t ^ 2 * b t ^ 4) ^ 2 := by ring
    _ ≤ (∑ t, d t ^ 2) ^ 2 * ((∑ t, d t ^ 2) * (δ ^ 2 * ∑ t, b t ^ 8)) :=
      mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hD)) (sq_nonneg _)
    _ = _ := by ring

omit [DecidableEq τ] in
/-- The same inequality after taking the root. -/
theorem sum_sq_mul_sq_root (d b : τ → ℝ) {δ D S : ℝ} (hδ : 0 ≤ δ) (h0 : ∀ t, 0 ≤ d t)
    (hd : ∀ t, d t ≤ δ) (hD : 0 ≤ D) (hs : ∑ t, d t ^ 2 ≤ D ^ 2) (hS : ∑ t, b t ^ 8 ≤ S ^ 8) :
    ∑ t, d t ^ 2 * b t ^ 2 ≤ D ^ (3/2 : ℝ) * δ ^ (1/2 : ℝ) * S ^ 2 := by
  have e1 : (D ^ (3/2 : ℝ)) ^ 4 = D ^ 6 := by
    rw [← Real.rpow_mul_natCast hD, ← Real.rpow_natCast]; norm_num
  have e2 : (δ ^ (1/2 : ℝ)) ^ 4 = δ ^ 2 := by
    rw [← Real.rpow_mul_natCast hδ, ← Real.rpow_natCast]; norm_num
  refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
  rw [mul_pow, mul_pow, e1, e2, ← pow_mul]
  refine (sum_sq_mul_sq_le d b fun t => pow_le_pow_left₀ (h0 t) (hd t) 2).trans ?_
  have h1 : (∑ t, d t ^ 2) ^ 3 ≤ D ^ 6 := by
    rw [show D ^ 6 = (D ^ 2) ^ 3 by ring]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun t _ => sq_nonneg _) hs 3
  exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) hS
    (Finset.sum_nonneg fun t _ => (by decide : Even 8).pow_nonneg _) (by positivity)

/-- positive/creation.md (3), the second consequence, as an inequality of integer powers. -/
theorem insert_same_pow (K : Matrix E A ℝ) (G : E → Matrix X Y ℝ) (ta : A → τ) (tx : X → τ)
    {Bl : τ → ℝ} (hl : ∀ i t, norm 4 (rowPart tx t (G i)) ≤ Bl t) {δ : ℝ}
    (hd : ∀ t, norm 2 (columnPart ta t K) ≤ δ) :
    norm 4 (insertSame K G ta tx) ^ 8 ≤ norm 2 K ^ 6 * δ ^ 2 * ∑ t, Bl t ^ 8 := by
  calc
    _ = (norm 4 (insertSame K G ta tx) ^ 2) ^ 4 := by ring
    _ ≤ (∑ t, norm 2 (columnPart ta t K) ^ 2 * Bl t ^ 2) ^ 4 :=
      pow_le_pow_left₀ (sq_nonneg _) (insert_same K G ta tx hl) 4
    _ ≤ _ := sum_sq_mul_sq_le _ _ fun t => pow_le_pow_left₀ (norm_nonneg _ _) (hd t) 2
    _ = _ := by rw [sum_columnPart_two]; ring

/-- positive/creation.md (3), the second consequence. -/
theorem insert_same_mix (K : Matrix E A ℝ) (G : E → Matrix X Y ℝ) (ta : A → τ) (tx : X → τ)
    {Bl : τ → ℝ} (hl : ∀ i t, norm 4 (rowPart tx t (G i)) ≤ Bl t) {δ S : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ t, norm 2 (columnPart ta t K) ≤ δ) (hS : ∑ t, Bl t ^ 8 ≤ S ^ 8) :
    norm 4 (insertSame K G ta tx) ^ 2 ≤
      norm 2 K ^ (3/2 : ℝ) * δ ^ (1/2 : ℝ) * S ^ 2 :=
  (insert_same K G ta tx hl).trans (sum_sq_mul_sq_root _ _ hδ (fun _ => norm_nonneg _ _) hd
    (norm_nonneg _ _) (sum_columnPart_two ta K).le hS)

/-- The insertion without labels. -/
theorem insert_same_free (K : Matrix E A ℝ) (G : E → Matrix X Y ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hB : ∀ i, norm 4 (G i) ≤ B) :
    norm 4 (Matrix.of fun (p : E × A × X) (y : Y) => K p.1 p.2.1 * G p.1 p.2.2 y) ≤
      norm 2 K * B := by
  have h := insert_same_max K G (fun _ => ()) (fun _ => ())
    fun i t => (le_of_eq (by rw [rowPart_eq_self (fun _ => rfl)])).trans (hB i)
  have h1 : insertSame K G (fun _ => ()) (fun _ => ()) =
      Matrix.of fun (p : E × A × X) (y : Y) => K p.1 p.2.1 * G p.1 p.2.2 y := by
    ext p q; simp [insertSame]
  rw [h1, ← mul_pow] at h
  exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg (norm_nonneg _ _) hb) h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
