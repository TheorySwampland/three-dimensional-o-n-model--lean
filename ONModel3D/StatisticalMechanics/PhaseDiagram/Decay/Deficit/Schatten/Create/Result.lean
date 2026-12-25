module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Create.Corner
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Create.Other
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Create.Same
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Create.Contract
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Create.Two

/-! The insertion of tensors into the corner of a positive matrix, positive/creation.md (1)-(5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix

variable {E A Λ X Y τ : Type} [Fintype E] [Fintype A] [Fintype Λ] [Fintype X] [Fintype Y]
  [Fintype τ] [DecidableEq E] [DecidableEq A] [DecidableEq Λ] [DecidableEq X] [DecidableEq Y]
  [DecidableEq τ]

/-- The corners of a family of positive matrices with common bounds of the diagonal blocks. -/
structure Corner (A : E → Matrix (Y ⊕ X) (Y ⊕ X) ℝ) (CX : Matrix X X ℝ)
    (CY : Matrix Y Y ℝ) : Prop where
  pos : ∀ i, (A i).PosSemidef
  row : ∀ i, Below (A i).toBlocks₂₂ CX
  column : ∀ i, Below (A i).toBlocks₁₁ CY

omit [Fintype E] [Fintype X] [Fintype Y] [DecidableEq E] [DecidableEq X] [DecidableEq Y] in
/-- The structure with a block diagonal bound. -/
theorem Corner.of_diagonal {A : E → Matrix (Y ⊕ X) (Y ⊕ X) ℝ} {CX : Matrix X X ℝ}
    {CY : Matrix Y Y ℝ} (h : ∀ i, (A i).PosSemidef)
    (h' : ∀ i, Below (A i) (fromBlocks CY 0 0 CX)) : Corner A CX CY :=
  ⟨h, fun i => (below_toBlock (h' i)).1, fun i => (below_toBlock (h' i)).2⟩

variable {F : E → Matrix (Y ⊕ X) (Y ⊕ X) ℝ} {CX : Matrix X X ℝ} {CY : Matrix Y Y ℝ}

omit [Fintype E] [DecidableEq E] in
theorem Corner.norm_le (h : Corner F CX CY) (i : E) :
    norm 4 (F i).toBlocks₂₁ ≤ √(norm 4 CX * norm 4 CY) :=
  Real.le_sqrt_of_sq_le (norm_corner_le (h.pos i) (h.row i) (h.column i))

omit [Fintype E] [DecidableEq E] [Fintype τ] in
theorem Corner.norm_row_le (h : Corner F CX CY) (l : X → τ) (i : E) (t : τ) :
    norm 4 (rowPart l t (F i).toBlocks₂₁) ≤
      √(norm 4 (rowPart l t (columnPart l t CX)) * norm 4 CY) :=
  Real.le_sqrt_of_sq_le (norm_corner_row_le (h.pos i) (h.row i) (h.column i) l t)

omit [Fintype E] [DecidableEq E] [Fintype τ] in
theorem Corner.norm_column_le (h : Corner F CX CY) (l : Y → τ) (i : E) (t : τ) :
    norm 4 (columnPart l t (F i).toBlocks₂₁) ≤
      √(norm 4 CX * norm 4 (rowPart l t (columnPart l t CY))) :=
  Real.le_sqrt_of_sq_le (norm_corner_column_le (h.pos i) (h.row i) (h.column i) l t)

/-- positive/creation.md (1), the block bounds in the eighth power. -/
theorem sum_row_bound_le (CX : Matrix X X ℝ) (CY : Matrix Y Y ℝ) (l : X → τ) :
    ∑ t, √(norm 4 (rowPart l t (columnPart l t CX)) * norm 4 CY) ^ 8 ≤
      √(norm 4 CX * norm 4 CY) ^ 8 := by
  refine (sum_corner_pow_le CX l (norm_nonneg 4 CY) fun t => (Real.sq_sqrt
    (mul_nonneg (norm_nonneg _ _) (norm_nonneg _ _))).le).trans (le_of_eq ?_)
  rw [show 8 = 2 * 4 from rfl, pow_mul,
    Real.sq_sqrt (mul_nonneg (norm_nonneg _ _) (norm_nonneg _ _))]

/-- (2) for a corner, the label on the new tensor. -/
theorem Corner.other_sum (h : Corner F CX CY) (K : Matrix E A ℝ) (ta : A → τ) (ty : Y → τ) :
    norm 4 (insertOther K (fun i => (F i).toBlocks₂₁) ta ty) ^ 4 ≤
      (∑ t, norm 4 (columnPart ta t K) ^ 4) * (norm 4 CX * norm 4 CY) ^ 2 := by
  refine (insert_other_sum K _ ta ty h.norm_le).trans (le_of_eq ?_)
  rw [show 4 = 2 * 2 from rfl, pow_mul (√_),
    Real.sq_sqrt (mul_nonneg (norm_nonneg _ _) (norm_nonneg _ _))]

/-- (2) for a corner, the gain on the blocks of the corner. -/
theorem Corner.other_max (h : Corner F CX CY) (K : Matrix E A ℝ) (ta : A → τ) (ty : Y → τ)
    {θ : ℝ} (hθ : ∀ t, norm 4 (rowPart ty t (columnPart ty t CY)) ≤ θ) (h0 : 0 ≤ θ) :
    norm 4 (insertOther K (fun i => (F i).toBlocks₂₁) ta ty) ^ 4 ≤
      norm 4 K ^ 4 * (norm 4 CX ^ 2 * norm 4 CY * θ) := by
  refine (insert_other_max K _ ta ty h.norm_le (β := √(norm 4 CX * θ)) fun i t =>
    (h.norm_column_le ty i t).trans (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (hθ t) (norm_nonneg _ _)))).trans (le_of_eq ?_)
  rw [mul_pow (√_), Real.sq_sqrt (mul_nonneg (norm_nonneg _ _) (norm_nonneg _ _)),
    Real.sq_sqrt (mul_nonneg (norm_nonneg _ _) h0)]
  ring

omit [DecidableEq E] in
/-- (3) for a corner, the gain on the new tensor. -/
theorem Corner.same_mix (h : Corner F CX CY) (K : Matrix E A ℝ) (ta : A → τ) (tx : X → τ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : ∀ t, norm 2 (columnPart ta t K) ≤ δ) :
    norm 4 (insertSame K (fun i => (F i).toBlocks₂₁) ta tx) ^ 2 ≤
      norm 2 K ^ (3/2 : ℝ) * δ ^ (1/2 : ℝ) * (norm 4 CX * norm 4 CY) := by
  have := insert_same_mix K _ ta tx (h.norm_row_le tx) hδ hd (sum_row_bound_le CX CY tx)
  rwa [Real.sq_sqrt (mul_nonneg (norm_nonneg _ _) (norm_nonneg _ _))] at this

omit [DecidableEq E] in
/-- (3) for a corner, the gain on the blocks of the corner. -/
theorem Corner.same_max (h : Corner F CX CY) (K : Matrix E A ℝ) (ta : A → τ) (tx : X → τ)
    {θ : ℝ} (hθ : ∀ t, norm 4 (rowPart tx t (columnPart tx t CX)) ≤ θ) (h0 : 0 ≤ θ) :
    norm 4 (insertSame K (fun i => (F i).toBlocks₂₁) ta tx) ^ 2 ≤
      norm 2 K ^ 2 * (θ * norm 4 CY) := by
  have := insert_same_max K _ ta tx (β := √(θ * norm 4 CY)) fun i t =>
    (h.norm_row_le tx i t).trans (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_right (hθ t) (norm_nonneg _ _)))
  rwa [Real.sq_sqrt (mul_nonneg h0 (norm_nonneg _ _))] at this

/-- (5) for a corner and a Hilbert-Schmidt factor. -/
theorem Corner.two_mix (h : Corner F CX CY) (K : Matrix E A ℝ) (L : Matrix E Λ ℝ) (ta : A → τ)
    (tx : X → τ) (time : E → ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ t, norm 2 (columnPart ta t K) ≤ δ) :
    Cost (insertTwo K L (fun i => (F i).toBlocks₂₁) ta tx time) (norm 4 L *
      √(norm 2 K ^ (3/2 : ℝ) * δ ^ (1/2 : ℝ) * (norm 4 CX * norm 4 CY))) := by
  refine (insert_two K L _ ta tx time (h.norm_row_le tx)).mono
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (norm_nonneg _ _))
  have h1 : ∑ t, norm 4 (columnPart ta t K) ^ 2 ≤ norm 2 K ^ 2 :=
    (Finset.sum_le_sum fun t _ => pow_le_pow_left₀ (norm_nonneg _ _)
      (norm_four_le_two _) 2).trans (sum_columnPart_two ta K).le
  have := sum_sq_mul_sq_root _ _ hδ (fun t => norm_nonneg 4 (columnPart ta t K))
    (fun t => (norm_four_le_two _).trans (hd t)) (norm_nonneg 2 K) h1
    (sum_row_bound_le CX CY tx)
  rwa [Real.sq_sqrt (mul_nonneg (norm_nonneg _ _) (norm_nonneg _ _))] at this

/-- (5) for a corner with a common bound of the blocks, the static part after (6). -/
theorem Corner.two_count (h : Corner F CX CY) (K : Matrix E A ℝ) (L : Matrix E Λ ℝ)
    (ta : A → τ) (tx : X → τ) (time : E → ℕ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hd : ∀ t, norm 4 (columnPart ta t K) ≤ κ) :
    Cost (insertTwo K L (fun i => (F i).toBlocks₂₁) ta tx time) (norm 4 L *
      (κ * √((Fintype.card τ : ℝ) ^ (3/4 : ℝ) * (norm 4 CX * norm 4 CY)))) := by
  refine (insert_two K L _ ta tx time (h.norm_row_le tx)).mono
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩) (norm_nonneg _ _))
  have hc := mul_nonneg (norm_nonneg 4 CX) (norm_nonneg 4 CY)
  have h1 := sum_sq_mul_sq_root (fun _ : τ => 1) _ zero_le_one (fun _ => zero_le_one)
    (fun _ => le_rfl) (Real.sqrt_nonneg (Fintype.card τ : ℝ))
    (by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; simp) (sum_row_bound_le CX CY tx)
  rw [Real.sq_sqrt hc, Real.one_rpow, mul_one, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (Nat.cast_nonneg _), show (1/2 : ℝ) * (3/2) = 3/4 by norm_num] at h1
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) hc)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (sq_nonneg κ))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [one_pow, one_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _ _) (hd t) 2) (sq_nonneg _)

omit [Fintype τ] [DecidableEq τ] in
/-- (5) without labels. -/
theorem insert_two_free (K : Matrix E A ℝ) (L : Matrix E Λ ℝ) (G : E → Matrix X Y ℝ)
    (time : E → ℕ) {B : ℝ} (hb : 0 ≤ B) (hB : ∀ i, norm 4 (G i) ≤ B) :
    Cost (fun s => Matrix.of fun (p : A × Λ × X) y =>
      ∑ i with time i ≤ s, K i p.1 * L i p.2.1 * G i p.2.2 y)
      (norm 4 L * (norm 4 K * B)) := by
  have h := insert_two K L G (fun _ => ()) (fun _ => ()) time (Bl := fun _ => B)
    fun i t => (le_of_eq (by rw [rowPart_eq_self (fun _ => rfl)])).trans (hB i)
  have h1 : insertTwo K L G (fun _ => ()) (fun _ => ()) time = fun s =>
      Matrix.of fun (p : A × Λ × X) y =>
        ∑ i with time i ≤ s, K i p.1 * L i p.2.1 * G i p.2.2 y := by
    ext s p y; simp [insertTwo]
  rw [h1] at h
  refine h.mono (le_of_eq ?_)
  rw [Finset.univ_unique, Finset.sum_singleton, columnPart_eq_self (fun _ => rfl), ← mul_pow,
    Real.sqrt_sq (mul_nonneg (norm_nonneg _ _) hb)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
