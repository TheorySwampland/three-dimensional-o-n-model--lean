module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Create.Block

/-! The contraction with an existing noise matrix, positive/creation.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix

variable {E A X Y τ : Type} [Fintype E] [Fintype A] [Fintype X] [Fintype Y]
  [DecidableEq A] [DecidableEq X] [DecidableEq Y]

/-- A product of a fixed matrix with the early rows of another one. -/
theorem cost_product (K : Matrix E A ℝ) (V : Matrix E Y ℝ) (time : E → ℕ) :
    Cost (fun s => Kᵀ * early time s V) (norm 4 K * norm 4 V) :=
  ⟨E, _, time, K, V, fun _ => rfl,
    mul_le_mul_of_nonneg_right (top_le_norm (by norm_num) K) (norm_nonneg _ _)⟩

theorem Cost.mono {Z : ℕ → Matrix A Y ℝ} {c d : ℝ} (h : Cost Z c) (hd : c ≤ d) : Cost Z d := by
  obtain ⟨R, i, t, X, V, h1, h2⟩ := h
  exact ⟨R, i, t, X, V, h1, h2.trans hd⟩

variable [DecidableEq τ]

/-- The family `Z s (a,x) y = ∑ K i a * (P_t H) (i,x) y` over the times at most `s`, with
`t` the label of `a`. -/
def contract (K : Matrix E A ℝ) (H : Matrix (E × X) Y ℝ) (ta : A → τ) (tx : X → τ)
    (time : E → ℕ) (s : ℕ) : Matrix (A × X) Y ℝ :=
  Matrix.of fun p y => ∑ i with time i ≤ s,
    K i p.1 * if tx p.2 = ta p.1 then H (i, p.2) y else 0

/-- The block operator with the weights `w`. -/
def gate (K : Matrix E A ℝ) (ta : A → τ) (tx : X → τ) (w : τ → ℝ) :
    Matrix (E × X) (A × X) ℝ :=
  Matrix.of fun p q => if q.2 = p.2 then (w (tx p.2) • columnPart ta (tx p.2) K) p.1 q.1 else 0

theorem top_gate_le (K : Matrix E A ℝ) (ta : A → τ) (tx : X → τ) (w : τ → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ t, |w t| * norm 4 (columnPart ta t K) ≤ c) :
    top (gate K ta tx w) ≤ c := by
  have hK (t : τ) : top (w t • columnPart ta t K) ≤ c := by
    refine (top_le_norm (p := 4) (by norm_num) _).trans ?_
    rw [norm_smul (by norm_num)]; exact h t
  refine top_le_of_form hc _ fun f => ?_
  have h1 (i : E) (x : X) : (gate K ta tx w *ᵥ f) (i, x) =
      ((w (tx x) • columnPart ta (tx x) K) *ᵥ fun a => f (a, x)) i := by
    simp only [mulVec, dotProduct, gate, of_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
  calc
    _ = ∑ x, ((w (tx x) • columnPart ta (tx x) K) *ᵥ fun a => f (a, x)) ⬝ᵥ
        ((w (tx x) • columnPart ta (tx x) K) *ᵥ fun a => f (a, x)) := by
      rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
      simp only [h1]; rfl
    _ ≤ ∑ x, c ^ 2 * ((fun a => f (a, x)) ⬝ᵥ fun a => f (a, x)) :=
      Finset.sum_le_sum fun x _ => form_le_of_top hc _ (hK (tx x)) _
    _ = _ := by
      rw [← Finset.mul_sum, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]; rfl

omit [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] in
/-- The factorization with weights on the two sides. -/
theorem contract_eq (K : Matrix E A ℝ) (H : Matrix (E × X) Y ℝ) (ta : A → τ) (tx : X → τ)
    (time : E → ℕ) (w c : τ → ℝ) (h : ∀ i a, w (ta a) * c (ta a) * K i a = K i a) (s : ℕ) :
    contract K H ta tx time s = (gate K ta tx w)ᵀ * early (fun p => time p.1) s
      (Matrix.of fun p y => c (tx p.2) * H p y) := by
  ext ⟨a, x⟩ y
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [contract, gate, early, transpose_apply, of_apply, Finset.sum_filter,
    Matrix.smul_apply, columnPart_apply, smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hs : time i ≤ s
  · by_cases ht : tx x = ta a
    · simp only [hs, ht, ite_true]; linear_combination -(H (i, x) y) * h i a
    · simp [ht, Ne.symm ht]
  · simp [hs]

variable [Fintype τ] [DecidableEq E]

omit [DecidableEq X] [DecidableEq E] [Fintype E] in
/-- Weights that depend on the label of the row. -/
theorem norm_weight_le [DecidableEq X] (H : Matrix X Y ℝ) (l : X → τ) (c : τ → ℝ) :
    norm 4 (Matrix.of fun p y => c (l p) * H p y) ^ 4 ≤
      ∑ t, c t ^ 4 * (norm 4 (rowPart l t H) * norm 4 H) ^ 2 := by
  have h1 (p q : X) : ((Matrix.of fun p y => c (l p) * H p y) *
      (Matrix.of fun p y => c (l p) * H p y)ᵀ) p q = c (l p) * c (l q) * (H * Hᵀ) p q := by
    simp only [Matrix.mul_apply, transpose_apply, of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hs (p q : X) : (H * Hᵀ) p q = (H * Hᵀ) q p := by
    simp only [Matrix.mul_apply, transpose_apply, mul_comm]
  rw [norm_four_pow_row]
  simp only [h1]
  refine (sum_le_of_swap _ (fun p q => c (l p) ^ 4 * (H * Hᵀ) p q ^ 2) fun p q => ?_).trans ?_
  · rw [hs q p]
    nlinarith [mul_nonneg (sq_nonneg (c (l p) ^ 2 - c (l q) ^ 2)) (sq_nonneg ((H * Hᵀ) p q))]
  · rw [sum_label l fun t p => ∑ q, c t ^ 4 * (H * Hᵀ) p q ^ 2]
    refine Finset.sum_le_sum fun t _ => ?_
    have h2 : (∑ p, if l p = t then ∑ q, c t ^ 4 * (H * Hᵀ) p q ^ 2 else 0) =
        c t ^ 4 * norm 2 (rowPart l t H * Hᵀ) ^ 2 := by
      rw [norm_two_sq, rowPart_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : l p = t <;> simp [rowPart_apply, h, Finset.mul_sum]
    rw [h2]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _ _)
      ((norm_two_mul_le _ _).trans ?_) 2) ((by decide : Even 4).pow_nonneg _)
    rw [norm_transpose (by norm_num)]

omit [Fintype τ] [DecidableEq E] in
/-- positive/creation.md (4), the first bound. -/
theorem contract_max (K : Matrix E A ℝ) (H : Matrix (E × X) Y ℝ) (ta : A → τ) (tx : X → τ)
    (time : E → ℕ) {κ : ℝ} (hκ : 0 ≤ κ) (h : ∀ t, norm 4 (columnPart ta t K) ≤ κ) :
    Cost (contract K H ta tx time) (κ * norm 4 H) := by
  refine ⟨E × X, inferInstance, fun p => time p.1, gate K ta tx fun _ => 1,
    Matrix.of fun p y => 1 * H p y, contract_eq K H ta tx time _ (fun _ => 1)
      (fun _ _ => by ring), ?_⟩
  have e : (Matrix.of fun p y => 1 * H p y) = H := by ext p y; simp
  rw [e]
  exact mul_le_mul_of_nonneg_right (top_gate_le K ta tx _ hκ fun t => by simpa using h t)
    (norm_nonneg _ _)

/-- positive/creation.md (4), the second bound. -/
theorem contract_mix (K : Matrix E A ℝ) (H : Matrix (E × X) Y ℝ) (ta : A → τ) (tx : X → τ)
    (time : E → ℕ) {η : ℝ} (h : ∀ t, norm 4 (rowPart (fun p : E × X => tx p.2) t H) ≤ η) :
    Cost (contract K H ta tx time) (norm 4 K * √(norm 4 H * η)) := by
  set a : τ → ℝ := fun t => norm 4 (columnPart ta t K) with ha
  have hz (i : E) (b : A) (h0 : a (ta b) = 0) : K i b = 0 := by
    have h1 := norm_four_pow (columnPart ta (ta b) K)
    have h2 := top_le_norm (p := 4) (by norm_num) (columnPart ta (ta b) K)
    have h3 := form_le_of_top le_rfl _ (h2.trans_eq h0) (Pi.single b 1)
    have h4 : (columnPart ta (ta b) K *ᵥ Pi.single b 1) i = K i b := by
      simp [mulVec_single, columnPart_apply]
    have h5 := Finset.single_le_sum (f := fun i =>
      (columnPart ta (ta b) K *ᵥ Pi.single b 1) i * (columnPart ta (ta b) K *ᵥ Pi.single b 1) i)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
    rw [h4] at h5
    rw [dotProduct] at h3
    nlinarith [h5.trans h3]
  refine ⟨E × X, inferInstance, fun p => time p.1, gate K ta tx fun t => (a t)⁻¹,
    Matrix.of fun p y => a (tx p.2) * H p y, contract_eq K H ta tx time _ a (fun i b => ?_), ?_⟩
  · by_cases h0 : a (ta b) = 0
    · rw [hz i b h0, mul_zero]
    · rw [inv_mul_cancel₀ h0, one_mul]
  have h1 : top (gate K ta tx fun t => (a t)⁻¹) ≤ 1 :=
    top_gate_le K ta tx _ zero_le_one fun t => by
      rw [abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _ _))]
      exact inv_mul_le_one
  have h2 : norm 4 (Matrix.of fun p y => a (tx p.2) * H p y) ≤ norm 4 K * √(norm 4 H * η) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0)
      (mul_nonneg (norm_nonneg _ _) (Real.sqrt_nonneg _)) ?_
    refine (norm_weight_le H (fun p : E × X => tx p.2) a).trans ?_
    calc
      _ ≤ ∑ t, a t ^ 4 * (η * norm 4 H) ^ 2 := Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _ _)
          (norm_nonneg _ _)) (mul_le_mul_of_nonneg_right (h t) (norm_nonneg _ _)) 2)
          (pow_nonneg (norm_nonneg _ _) _)
      _ = (∑ t, a t ^ 4) * (norm 4 H * η) ^ 2 := by rw [← Finset.sum_mul]; ring
      _ ≤ norm 4 K ^ 4 * (norm 4 H * η) ^ 2 :=
        mul_le_mul_of_nonneg_right (sum_columnPart_four ta K) (sq_nonneg _)
      _ = _ := by
        rcases isEmpty_or_nonempty τ with hτ | ⟨⟨t⟩⟩
        · rcases isEmpty_or_nonempty A with hA | ⟨⟨b⟩⟩
          · have : norm 4 K = 0 := by
              have := norm_four_pow K
              simpa using this
            simp [this]
          · exact (hτ.false (ta b)).elim
        · have hη : 0 ≤ η := (norm_nonneg _ _).trans (h t)
          have hs : √(norm 4 H * η) ^ 4 = (norm 4 H * η) ^ 2 := by
            rw [show 4 = 2 * 2 from rfl, pow_mul,
              Real.sq_sqrt (mul_nonneg (norm_nonneg _ _) hη)]
          rw [mul_pow (norm 4 K), hs]
  calc
    _ ≤ 1 * norm 4 (Matrix.of fun p y => a (tx p.2) * H p y) :=
      mul_le_mul_of_nonneg_right h1 (norm_nonneg _ _)
    _ ≤ _ := by rw [one_mul]; exact h2

omit [Fintype τ] [DecidableEq τ] [DecidableEq E] in
/-- The contraction without labels. -/
theorem contract_free (K : Matrix E A ℝ) (H : Matrix (E × X) Y ℝ) (time : E → ℕ) :
    Cost (fun s => Matrix.of fun (p : A × X) y => ∑ i with time i ≤ s, K i p.1 * H (i, p.2) y)
      (norm 4 K * norm 4 H) := by
  have h := contract_max K H (fun _ => ()) (fun _ => ()) time (norm_nonneg 4 K)
    fun t => (le_of_eq (by rw [columnPart_eq_self (fun _ => rfl)]))
  have h1 : contract K H (fun _ => ()) (fun _ => ()) time = fun s =>
      Matrix.of fun (p : A × X) y => ∑ i with time i ≤ s, K i p.1 * H (i, p.2) y := by
    ext s p y; simp [contract]
  rwa [h1] at h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
