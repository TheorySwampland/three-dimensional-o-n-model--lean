module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Part

/-! The insertion of new labels with a near neighbour: the terms are averaged over the
neighbours, which are moved to a fixed slot. See positive/insert.md, (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Finset Schatten

variable {V : Type} {b k : ℕ} (Λ : Scale V)

/-- Two heights differ at most by `w`. -/
def Close (w h h' : ℕ) : Prop := (h' : ℤ) - h ≤ w ∧ (h : ℤ) - h' ≤ w

instance (w h h' : ℕ) : Decidable (Close w h h') := by unfold Close; infer_instance

/-- The number of the old labels near the first of the new labels. -/
def nearCount [NeZero b] (w : ℕ) (z : Fin (b+k) → V) (S : Pick b k) : ℕ :=
  #{c : Fin k | Close w (Λ.height (z (S.equiv (.inl (S.lead (Λ.height ∘ z))))))
    (Λ.height (z (S.equiv (.inr c))))}

/-- The rank of the last new label lies between `r` and `2 * r`. -/
def Middle [NeZero b] (r : ℕ) (z : Fin (b+k) → V) (S : Pick b k) : Prop :=
  r ≤ rank (Λ.height ∘ z) (S.equiv (.inl (S.lead (Λ.height ∘ z)))) ∧
    rank (Λ.height ∘ z) (S.equiv (.inl (S.lead (Λ.height ∘ z)))) < 2*r

instance [NeZero b] (r : ℕ) (z : Fin (b+k) → V) (S : Pick b k) : Decidable (Middle Λ r z S) := by
  unfold Middle; infer_instance

/-- The costs of the full table and of the old slots differ by a large amount. -/
def Apart (r w : ℕ) (z : Fin (b+k) → V) (S : Pick b k) : Prop :=
  Shape.cost Λ.A Λ.L Λ.T (Λ.height ∘ (S.split z).2) + w * ((min r k : ℕ) : ℝ) ^ Λ.A ≤
    Shape.cost Λ.A Λ.L Λ.T (Λ.height ∘ z)

/-- The alternative for the new labels of a large rank. -/
theorem apart_or_near [NeZero b] {r w : ℕ} (hr : Λ.L + b ≤ r) (z : Fin (b+k) → V) (S : Pick b k)
    (h : Middle Λ r z S) : Apart Λ r w z S ∨
      0 < nearCount Λ w z S ∧ k ≤ 4 * r * nearCount Λ w z S := by
  set x := S.equiv (.inl (S.lead (Λ.height ∘ z))) with hx
  have h1 : rank (Λ.height ∘ z) x < b + k := by
    refine (rank_lt_card x).trans_le ((card_le_univ _).trans_eq (Fintype.card_fin _))
  have h2 := h.1
  have h3 := h.2
  rw [← hx] at h2 h3
  have h4 := Shape.insert_alternative (A := Λ.A) (L := Λ.L) (T := Λ.T) (h := Λ.height ∘ z) S.old
    (x := x) (fun y hy => by
      have := S.equiv.injective hy
      simp at this) (fun a => Λ.height_le _) (r := r) (w := w)
    (h2.trans (rank_lt_card x).le) ((card_above_le x).trans_lt h3) Λ.one_le (by omega)
    (by rw [Fintype.card_fin]; omega) Λ.A_nonneg
  rw [Fintype.card_fin] at h4
  refine h4.imp (fun h => h) fun h => ?_
  have h5 : 0 < nearCount Λ w z S := by
    obtain ⟨y,hy⟩ := h.1
    exact card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ y, hy⟩⟩
  have h6 : k < nearCount Λ w z S + 2*r := h.2
  refine ⟨h5, ?_⟩
  nlinarith

/-- The index of the slot to which a neighbour is moved. -/
def slotOf (c : Fin k) : Fin 2 := if c.val = 0 then 0 else 1

/-- The slot to which a neighbour is moved: the first two slots are used. -/
def target (c : Fin k) : Fin k := if h : 1 < k ∧ c.val ≠ 0 then ⟨1,h.1⟩ else c

theorem target_val (c : Fin k) : (target c).val = (slotOf c).val := by
  unfold target slotOf
  have h := c.isLt
  split_ifs with h1 h2 h2
  · exact absurd h2 h1.2
  · rfl
  · exact h2
  · omega

variable [Fintype V] [DecidableEq V]

/-- The insertion with a neighbour, for the last new label in the slot `a` and a neighbour which is
moved to the slot `s`. -/
def nearPart [NeZero b] (Λ : Scale V) (k w : ℕ) (P : (Fin (b+k) → V) → Pick b k → Prop)
    [∀ z S, Decidable (P z S)] (a : Fin b) (s : Fin 2) :
    Matrix (Fin (b+k) → V) ((Fin b → V) × (Fin k → V)) ℝ :=
  gather (fun q : Pick b k × Fin k => q.1.swapped (target q.2) q.2) fun z q =>
    if P z q.1 ∧ q.1.lead (Λ.height ∘ z) = a ∧ slotOf q.2 = s ∧
      Close w (Λ.height (z (q.1.equiv (.inl (q.1.lead (Λ.height ∘ z))))))
        (Λ.height (z (q.1.equiv (.inr q.2)))) then Λ.coef z q.1 / nearCount Λ w z q.1 else 0

theorem top_nearPart_le [NeZero b] {w m : ℕ} {D : ℝ} (hD : 0 ≤ D)
    {P : (Fin (b+k) → V) → Pick b k → Prop} [∀ z S, Decidable (P z S)]
    (hP : ∀ z S, P z S → (∀ i ∈ S.1, rank (Λ.height ∘ z) i < m) ∧ 0 < nearCount Λ w z S ∧
      (k:ℝ) ≤ D * nearCount Λ w z S) (a : Fin b) (s : Fin 2) :
    top (nearPart Λ k w P a s) ≤ (Λ.v^b)⁻¹ * √((m:ℝ)^b * D) := by
  have h0 := Λ.norming_nonneg b k
  let θ : (Fin (b+k) → V) → Pick b k × Fin k → ℝ := fun z q =>
    if P z q.1 ∧ q.1.lead (Λ.height ∘ z) = a ∧ slotOf q.2 = s ∧
      Close w (Λ.height (z (q.1.equiv (.inl (q.1.lead (Λ.height ∘ z))))))
        (Λ.height (z (q.1.equiv (.inr q.2)))) then Λ.coef z q.1 / nearCount Λ w z q.1 else 0
  have h1 (z : Fin (b+k) → V) (q : Pick b k × Fin k) : 0 ≤ θ z q := by
    simp only [θ]
    split_ifs
    · exact div_nonneg (Λ.coef_nonneg _ _) (Nat.cast_nonneg _)
    · exact le_rfl
  refine (top_gather (r := (m:ℝ)^b * Λ.norming b k)
    (c := (b+k).choose b * (Λ.norming b k * D)) (by positivity) (by positivity)
    (fun z => ?_) fun x => ?_).trans (Λ.norming_sq b k (by positivity) hD)
  · change ∑ q, |θ z q| ≤ _
    rw [Fintype.sum_prod_type]
    have h2 (S : Pick b k) : ∑ c, |θ z (S,c)| ≤ if P z S then Λ.norming b k else 0 := by
      by_cases h3 : P z S
      · rw [ite_eq_left h3]
        have h4 := (hP z S h3).2.1
        have h5 (c : Fin k) : |θ z (S,c)| ≤ if Close w
            (Λ.height (z (S.equiv (.inl (S.lead (Λ.height ∘ z))))))
              (Λ.height (z (S.equiv (.inr c)))) then Λ.coef z S / nearCount Λ w z S else 0 := by
          rw [abs_of_nonneg (h1 z _)]
          simp only [θ]
          split_ifs with h6 h7 h7
          · exact le_rfl
          · exact absurd h6.2.2.2 h7
          · exact div_nonneg (Λ.coef_nonneg _ _) (Nat.cast_nonneg _)
          · exact le_rfl
        refine (sum_le_sum fun c _ => h5 c).trans ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        change (nearCount Λ w z S : ℝ) * _ ≤ _
        rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr h4).ne']
        exact Λ.coef_le z S
      · rw [ite_eq_right h3]
        refine (sum_eq_zero fun c _ => ?_).le
        simp only [θ, h3, false_and, ite_false, abs_zero]
    refine (sum_le_sum fun S _ => h2 S).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ h0
    have h3 := (card_le_card (s := ({S | P z S} : Finset (Pick b k)))
      (t := ({S : Pick b k | ∀ i ∈ S.1, rank (Λ.height ∘ z) i < m} : Finset _)) fun S hS =>
        mem_filter.mpr ⟨mem_univ S, (hP z S (mem_filter.mp hS).2).1⟩).trans
          (Pick.card_low (Λ.height ∘ z) m)
    exact_mod_cast h3
  · change ∑ q, |θ _ q| ≤ _
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [Fintype.sum_prod_type]
      simp only [univ_eq_empty, sum_empty, sum_const_zero]
      positivity
    have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
    have h2 (z : Fin (b+k) → V) (q : Pick b k × Fin k) : |θ z q| ≤ Λ.norming b k * D / k := by
      rw [abs_of_nonneg (h1 z q)]
      simp only [θ]
      split_ifs with h3
      · obtain ⟨-,h4,h5⟩ := hP z q.1 h3.1
        have h4' : (0:ℝ) < nearCount Λ w z q.1 := Nat.cast_pos.mpr h4
        rw [div_le_div_iff₀ h4' hk']
        have h6 := mul_le_mul (Λ.coef_le z q.1) h5 hk'.le h0
        linarith
      · positivity
    refine (sum_le_sum fun q _ => h2 _ q).trans ?_
    rw [sum_const, card_univ, Fintype.card_prod, Pick.card_pick, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_assoc, mul_div_cancel₀ _ hk'.ne']

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
