module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Cost

/-! The insertion of new slots into the tables of all orders at once, for every additive
cost: the cost of the split table and of its restrictions to pairs of adjacent windows pay for the
inserted table. See positive/insert.md, (5), (6) and the summation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten

variable {V ι : Type} [Fintype V] [DecidableEq V] {b n : ℕ} [NeZero b] (Λ : Scale V)

/-- The tables of all orders with the new slots inserted. -/
abbrev Full (V : Type) (b n : ℕ) : Type := Σ k : Fin n, (Fin (b+k.val) → V)

/-- The tables of all orders with separate new and old slots. -/
abbrev Split (V : Type) (b n : ℕ) : Type := Σ k : Fin n, (Fin b → V) × (Fin k.val → V)

/-- The insertion of the choices `P`. -/
def insertion (P : ∀ k, Pick b k → Prop) [∀ k, DecidablePred (P k)] (M : Split V b n → ι → ℝ)
    (z : Full V b n) (i : ι) : ℝ :=
  ∑ S : Pick b z.1.val, if P z.1.val S then Λ.coef z.2 S * M ⟨z.1, S.split z.2⟩ i else 0

/-- The restriction to pairs of windows. -/
def blocks (w : ℕ) (a : Fin b) (s : Fin 2) (δ : Fin 3) (M : Split V b n → ι → ℝ)
    (q : Split V b n) (i : ι) : ℝ := block Λ w a s δ (fun q' => M ⟨q.1,q'⟩ i) q.2

/-- The table is symmetric in the old slots, as far as the neighbour is moved. -/
def Even (M : Split V b n → ι → ℝ) : Prop := ∀ (k : Fin n) x y (c : Fin k.val) i,
  M ⟨k, (x, fun j => y (Equiv.swap (target c) c j))⟩ i = M ⟨k,(x,y)⟩ i

omit [DecidableEq V] [NeZero b] in
theorem direct_apply {Z W : Fin n → Type} [∀ k, Fintype (W k)] (A : ∀ k, Matrix (Z k) (W k) ℝ)
    (f : (Σ k, W k) → ℝ) (k : Fin n) (z : Z k) :
    ∑ q, blockDiagonal' A ⟨k,z⟩ q * f q = ∑ q, A k z q * f ⟨k,q⟩ := by
  rw [Fintype.sum_sigma, sum_eq_single k]
  · simp only [blockDiagonal'_apply_eq]
  · intro k' _ hk
    exact sum_eq_zero fun j _ => by rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hk), zero_mul]
  · simp

/-- The cost of an insertion. The number `c` is the cost of the split table and `e i` the cost of
its restrictions to pairs of windows of the width `w i`. -/
theorem insertion_cost (𝒦 : Costing ι) {r₀ m : ℕ} (hL : Λ.L + b ≤ r₀) (hb : 2*b ≤ r₀)
    (hm : b + n ≤ r₀ * 2^m) {w : ℕ → ℕ} (hw : ∀ i, 0 < w i) (P : ∀ k, Pick b k → Prop)
    [∀ k, DecidablePred (P k)] {M : Split V b n → ι → ℝ} (hM : Even M) {c : ℝ} (hc : 0 ≤ c)
    (h : 𝒦.le M c) {e : ℕ → ℝ} (he : ∀ i, 0 ≤ e i)
    (h' : ∀ i < m, ∀ a s δ, 𝒦.le (blocks Λ (w i) a s δ M) (e i)) :
    𝒦.le (insertion Λ P M) ((Λ.v^b)⁻¹ * (√((r₀:ℝ)^b) * c + ∑ i ∈ range m,
      (√(((2*(r₀*2^i) : ℕ) : ℝ)^b) *
          Real.exp (-(w i * (((r₀*2^i : ℕ) : ℝ)/2)^Λ.A / (2*Λ.T))) * c +
        6 * b * (√(((2*(r₀*2^i) : ℕ) : ℝ)^b * (4*(r₀*2^i) : ℕ)) * e i)))) := by
  have h₀ : 0 < r₀ := by have := Λ.one_le; omega
  have hv : 0 ≤ (Λ.v^b)⁻¹ := inv_nonneg.mpr (pow_nonneg Λ.v_pos.le b)
  have h1 : insertion Λ P M = fun z i => (∑ q, blockDiagonal' (fun k : Fin n =>
      lowPart (k := k.val) Λ (P k.val) r₀) z q * M q i) + ∑ j ∈ range m,
        ((∑ q, blockDiagonal' (fun k : Fin n => farPart (k := k.val) Λ (P k.val) r₀ w j) z q *
          M q i) + ∑ a, ∑ s, ∑ δ, ∑ q, blockDiagonal' (fun k : Fin n =>
            closePart (k := k.val) Λ (P k.val) r₀ w j a s) z q * blocks Λ (w j) a s δ M q i) := by
    funext ⟨k,z⟩ i
    have hk : b + k.val ≤ r₀ * 2^m := by have := k.isLt; omega
    have h2 := insert_identity (k := k.val) Λ (P := P k.val) h₀ hL hw hk (fun q => M ⟨k,q⟩ i)
      (fun x y c => hM k x y c i) z
    simp only [direct_apply]
    exact h2
  have hlow : top (blockDiagonal' fun k : Fin n => lowPart (k := k.val) Λ (P k.val) r₀) ≤
      (Λ.v^b)⁻¹ * √((r₀:ℝ)^b) :=
    top_blockDiagonal'_le (by positivity) fun k => top_lowPart_le Λ
  have hfar (j : ℕ) : top (blockDiagonal' fun k : Fin n =>
      farPart (k := k.val) Λ (P k.val) r₀ w j) ≤ (Λ.v^b)⁻¹ * √(((2*(r₀*2^j) : ℕ) : ℝ)^b) *
        Real.exp (-(w j * (((r₀*2^j : ℕ) : ℝ)/2)^Λ.A / (2*Λ.T))) :=
    top_blockDiagonal'_le (mul_nonneg (mul_nonneg hv (Real.sqrt_nonneg _)) (Real.exp_pos _).le)
      fun k => top_farPart_le Λ hb j
  have hclose (j : ℕ) (a : Fin b) (s : Fin 2) : top (blockDiagonal' fun k : Fin n =>
      closePart (k := k.val) Λ (P k.val) r₀ w j a s) ≤
        (Λ.v^b)⁻¹ * √(((2*(r₀*2^j) : ℕ) : ℝ)^b * (4*(r₀*2^j) : ℕ)) :=
    top_blockDiagonal'_le (mul_nonneg hv (Real.sqrt_nonneg _)) fun k => top_closePart_le Λ hL j a s
  rw [h1]
  refine 𝒦.mono (le_of_eq ?_) (𝒦.add (𝒦.act_le hlow hc h) (𝒦.sum (range m)
    (c := fun j => (Λ.v^b)⁻¹ * √(((2*(r₀*2^j) : ℕ) : ℝ)^b) *
        Real.exp (-(w j * (((r₀*2^j : ℕ) : ℝ)/2)^Λ.A / (2*Λ.T))) * c +
      ∑ _a : Fin b, ∑ _s : Fin 2, ∑ _δ : Fin 3,
        (Λ.v^b)⁻¹ * √(((2*(r₀*2^j) : ℕ) : ℝ)^b * (4*(r₀*2^j) : ℕ)) * e j)
    fun j hj => 𝒦.add (𝒦.act_le (hfar j) hc h) (𝒦.sum univ fun a _ => 𝒦.sum univ fun s _ =>
      𝒦.sum univ fun δ _ => 𝒦.act_le (hclose j a s) (he j) (h' j (mem_range.mp hj) a s δ))))
  rw [mul_add, mul_sum]
  congr 1
  · ring
  · refine sum_congr rfl fun j _ => ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
