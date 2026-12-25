module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Vector

/-! Truncations of a matrix by the order of the labels cost a logarithm of the number
of labels in the operator norm, slow/far.md, the same layer of all tangent vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset
open Schatten (Bessel)

variable {I A C : Type} [Fintype I] [Fintype A] [Fintype C]


theorem indicator_lt (L : ℕ) {a b : ℕ} (ha : a < 2^L) (hb : b < 2^L) :
    (if a < b then (1:ℝ) else 0) =
      ∑ s ∈ range L, if a/2^s % 2 = 0 ∧ b/2^s = a/2^s + 1 then 1 else 0 := by
  induction L generalizing a b with
  | zero => simp at ha hb; simp [ha, hb]
  | succ L ih =>
    rw [sum_range_succ']
    have h1 := ih (a := a/2) (b := b/2) (by omega) (by omega)
    simp only [Nat.div_div_eq_div_mul, ← pow_succ'] at h1
    rw [← h1]
    simp only [pow_zero, Nat.div_one]
    by_cases h2 : a/2 < b/2
    · have h3 : a < b := by omega
      have h4 : ¬ (a % 2 = 0 ∧ b = a+1) := by omega
      simp [h2, h3, h4]
    · by_cases h4 : a % 2 = 0 ∧ b = a+1
      · have h3 : a < b := by omega
        rw [ite_eq_left h3, ite_eq_right h2, ite_eq_left h4, zero_add]
      · have h3 : ¬ a < b := by omega
        rw [ite_eq_right h3, ite_eq_right h2, ite_eq_right h4, zero_add]

/-- The bound of all rectangles below a given label. -/
def Block (G : Matrix I A ℝ) (a : I → ℕ) (b : A → ℕ) (Λ : ℝ) : Prop :=
  ∀ (t : ℕ) (c : A → ℝ), (∀ α, b α < t → c α = 0) →
    ∑ i with a i < t, (G *ᵥ c) i ^ 2 ≤ Λ * ∑ α, c α ^ 2

theorem Op.block {G : Matrix I A ℝ} {Λ : ℝ} (h : Op G Λ) (a : I → ℕ) (b : A → ℕ) :
    Block G a b Λ := fun _ c _ =>
  (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans (h c)

theorem Block.label {G : Matrix I A ℝ} {a : I → ℕ} {b : A → ℕ} {Λ : ℝ} (h : Block G a b Λ)
    (hΛ : 0 ≤ Λ) {L : ℕ} (ha : ∀ i, a i < 2^L) (hb : ∀ α, b α < 2^L) :
    Op (Matrix.of fun i α => if a i < b α then G i α else 0) (L^2 * Λ) := fun c => by
  have h1 (i : I) : (Matrix.of (fun i α => if a i < b α then G i α else 0) *ᵥ c) i =
      ∑ s ∈ range L, ∑ α, if a i/2^s % 2 = 0 ∧ b α/2^s = a i/2^s + 1 then G i α * c α else 0 := by
    rw [sum_comm, mulVec, dotProduct]
    refine sum_congr rfl fun α _ => ?_
    have h2 := congrArg (· * (G i α * c α)) (indicator_lt L (ha i) (hb α))
    simp only [ite_mul, one_mul, zero_mul, sum_mul] at h2
    rw [← h2, of_apply, ite_mul, zero_mul]
  simp only [h1]
  refine (sq_sum_le_card _ _).trans ?_
  rw [card_range, sq, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (sum_le_card_nsmul _ _ (Λ * ∑ α, c α ^ 2) fun s _ => ?_).trans (by simp)
  -- one level
  have h3 (x : ℕ) : ∑ i with a i/2^s = x, (∑ α, if a i/2^s % 2 = 0 ∧ b α/2^s = a i/2^s + 1 then
      G i α * c α else 0)^2 ≤ Λ * ∑ α, if b α/2^s = x+1 then c α ^ 2 else 0 := by
    have h4 := h ((x+1)*2^s) (fun α => if b α/2^s = x+1 then c α else 0) fun α hα => by
      rw [ite_eq_right]
      intro h5
      have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).mpr hα
      omega
    have h5 : ∑ α, (if b α/2^s = x+1 then c α else 0)^2 =
        ∑ α, if b α/2^s = x+1 then c α ^ 2 else 0 :=
      sum_congr rfl fun α _ => by split_ifs <;> simp
    rw [h5] at h4
    refine le_trans ?_ h4
    refine (sum_le_sum (g := fun i => (G *ᵥ fun α => if b α/2^s = x+1 then c α else 0) i ^ 2)
      fun i hi => ?_).trans (sum_le_sum_of_subset_of_nonneg (fun i hi => ?_)
        fun _ _ _ => sq_nonneg _)
    · rw [(mem_filter.mp hi).2]
      by_cases hx : x % 2 = 0
      · simp [hx, mulVec, dotProduct]
      · simp only [hx, false_and, ite_false, sum_const_zero]
        rw [zero_pow two_ne_zero]
        exact sq_nonneg _
    · rw [mem_filter] at hi ⊢
      exact ⟨hi.1, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).mp (by omega)⟩
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (2^L)) (g := fun i => a i/2^s)
    fun i _ => mem_range.mpr ((Nat.div_le_self _ _).trans_lt (ha i))]
  refine (sum_le_sum fun x _ => h3 x).trans ?_
  rw [← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => ?_) hΛ
  calc (∑ x ∈ range (2^L), if b α/2^s = x+1 then c α ^ 2 else 0) ≤
      ∑ x ∈ range (2^L), if x = b α/2^s - 1 then c α ^ 2 else 0 :=
        sum_le_sum fun x _ => by
          split_ifs with h6 h7
          · rfl
          · omega
          · exact sq_nonneg _
          · rfl
    _ ≤ c α ^ 2 := by
      rw [sum_ite_eq']
      split_ifs
      · rfl
      · exact sq_nonneg _

/-- The number of the labels of `S` up to a position. -/
def rank (S : Finset ℕ) (x : ℕ) : ℕ := #{y ∈ S | y ≤ x}

theorem rank_mono (S : Finset ℕ) : Monotone (rank S) := fun _ _ h =>
  card_le_card (monotone_filter_right S fun _ _ h' => h'.trans h)

theorem rank_le (S : Finset ℕ) (x : ℕ) : rank S x ≤ #S := card_filter_le _ _

theorem lt_iff_rank {S : Finset ℕ} {x y : ℕ} (hy : y ∈ S) : x < y ↔ rank S x < rank S y := by
  refine ⟨fun h => card_lt_card ?_, fun h => not_le.mp fun h' => (rank_mono S h').not_gt h⟩
  refine Finset.ssubset_iff_subset_ne.mpr ⟨monotone_filter_right S fun _ _ h' => h'.trans h.le, ?_⟩
  intro h'
  have : y ∈ {z ∈ S | z ≤ x} := h' ▸ mem_filter.mpr ⟨hy, le_rfl⟩
  exact absurd (mem_filter.mp this).2 (not_le.mpr h)

/-- The truncation by the order costs the logarithm of the number of nonzero columns. -/
theorem Block.order {G : Matrix I A ℝ} {a : I → ℕ} {b : A → ℕ} {Λ : ℝ} (h : Block G a b Λ)
    (hΛ : 0 ≤ Λ) {L : ℕ} {A₀ : Finset A} (h0 : ∀ i, ∀ α ∉ A₀, G i α = 0) (hL : #A₀ < 2^L) :
    Op (Matrix.of fun i α => if a i < b α then G i α else 0) (L^2 * Λ) := fun c => by
  classical
  let S := A₀.image b
  have hS : #S < 2^L := card_image_le.trans_lt hL
  have hG (c : A → ℝ) : G *ᵥ c = G *ᵥ fun α => if α ∈ A₀ then c α else 0 := by
    ext i
    refine sum_congr rfl fun α _ => ?_
    by_cases hα : α ∈ A₀ <;> simp [hα, h0 i α]
  have h1 : Block G (fun i => rank S (a i)) (fun α => rank S (b α)) Λ := fun t c hc => by
    by_cases hne : ({α ∈ A₀ | t ≤ rank S (b α)}).Nonempty
    · obtain ⟨α₀,hα₀,hmin⟩ := exists_min_image _ b hne
      rw [mem_filter] at hα₀
      have h2 := h (b α₀) (fun α => if α ∈ A₀ then c α else 0) fun α hα => by
        split_ifs with h3
        · by_contra h4
          exact (hmin α (mem_filter.mpr ⟨h3, not_lt.mp fun h5 => h4 (hc α h5)⟩)).not_gt hα
        · rfl
      rw [hG]
      refine (sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => sq_nonneg _).trans
        (h2.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => ?_) hΛ))
      · rw [mem_filter] at hi ⊢
        exact ⟨hi.1, not_le.mp fun h3 => (hα₀.2.trans (rank_mono S h3)).not_gt hi.2⟩
      · split_ifs
        · rfl
        · simpa using sq_nonneg (c α)
    · have h2 : (fun α => if α ∈ A₀ then c α else 0) = 0 := by
        ext α
        split_ifs with h3
        · exact hc α (not_le.mp fun h4 => hne ⟨α, mem_filter.mpr ⟨h3,h4⟩⟩)
        · rfl
      rw [hG, h2]
      simp only [mulVec_zero, Pi.zero_apply]
      simpa using mul_nonneg hΛ (sum_nonneg fun _ _ => sq_nonneg _)
  have h2 := h1.label hΛ (fun i => (rank_le S _).trans_lt hS) (fun α => (rank_le S _).trans_lt hS) c
  have h3 : (Matrix.of fun i α => if a i < b α then G i α else 0) =
      Matrix.of fun i α => if rank S (a i) < rank S (b α) then G i α else 0 := by
    ext i α
    by_cases hα : α ∈ A₀
    · simp only [of_apply, lt_iff_rank (S := S) (mem_image_of_mem b hα)]
    · simp [h0 i α hα]
  rwa [h3]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
