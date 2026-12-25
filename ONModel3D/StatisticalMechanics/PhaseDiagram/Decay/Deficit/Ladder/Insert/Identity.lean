module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Near

/-! The insertion of new slots as a sum of the operators for new labels of small rank,
for new labels far from the others and for new labels with a near neighbour. In the last case the
table is restricted to pairs of adjacent windows. See positive/insert.md, the section on
symmetrization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Finset Schatten

variable {V : Type} {b k : ℕ} (Λ : Scale V)

/-- The rank of the last new label is below `r`. -/
def Small [NeZero b] (r : ℕ) (z : Fin (b+k) → V) (S : Pick b k) : Prop :=
  rank (Λ.height ∘ z) (S.equiv (.inl (S.lead (Λ.height ∘ z)))) < r

instance [NeZero b] (r : ℕ) (z : Fin (b+k) → V) (S : Pick b k) : Decidable (Small Λ r z S) := by
  unfold Small; infer_instance

open scoped Classical in
instance (r w : ℕ) (z : Fin (b+k) → V) (S : Pick b k) : Decidable (Apart Λ r w z S) :=
  Classical.dec _

/-- The restriction of a table to the pairs of windows of the width `w` with the offset `δ`, for the
new slot `a` and the old slot `s`. -/
def block (w : ℕ) (a : Fin b) (s : Fin 2) (δ : Fin 3) (g : (Fin b → V) × (Fin k → V) → ℝ)
    (q : (Fin b → V) × (Fin k → V)) : ℝ :=
  if hs : s.val < k then
    if Λ.height (q.2 ⟨s.val,hs⟩) / w + 1 = Λ.height (q.1 a) / w + δ.val then g q else 0
  else 0

theorem close_window {w h h' : ℕ} (hw : 0 < w) (hc : Close w h h') :
    h' / w + 1 = h / w ∨ h' / w + 1 = h / w + 1 ∨ h' / w + 1 = h / w + 2 := by
  have h1 : h' / w ≤ h / w + 1 := by
    rw [← Nat.add_div_right h hw]
    exact Nat.div_le_div_right (by have := hc.1; omega)
  have h2 : h / w ≤ h' / w + 1 := by
    rw [← Nat.add_div_right h' hw]
    exact Nat.div_le_div_right (by have := hc.2; omega)
  omega

theorem sum_block {w : ℕ} (hw : 0 < w) (a : Fin b) (c : Fin k)
    (g : (Fin b → V) × (Fin k → V) → ℝ) (x : Fin b → V) (y : Fin k → V)
    (hc : Close w (Λ.height (x a)) (Λ.height (y c))) :
    ∑ δ : Fin 3, block Λ w a (slotOf c) δ g (x, fun i => y (Equiv.swap (target c) c i)) =
      g (x, fun i => y (Equiv.swap (target c) c i)) := by
  have hs : (slotOf c).val < k := by rw [← target_val]; exact (target c).isLt
  have h1 : (⟨(slotOf c).val,hs⟩ : Fin k) = target c := Fin.ext (target_val c).symm
  have h2 (δ : Fin 3) : block Λ w a (slotOf c) δ g (x, fun i => y (Equiv.swap (target c) c i)) =
      if Λ.height (y c) / w + 1 = Λ.height (x a) / w + δ.val then
        g (x, fun i => y (Equiv.swap (target c) c i)) else 0 := by
    rw [block, dite_eq_left hs]
    simp only [h1, Equiv.swap_apply_left]
  simp only [h2, Fin.sum_univ_three]
  rcases close_window hw hc with h | h | h <;> rw [h] <;> simp

theorem sum_out {ι : Type} [Fintype ι] (G : Fin b → Fin 2 → Fin 3 → ι → ℝ) :
    ∑ a, ∑ s, ∑ δ, ∑ i, G a s δ i = ∑ i, ∑ a, ∑ s, ∑ δ, G a s δ i := by
  refine (sum_congr rfl fun a _ => (sum_congr rfl fun s _ => sum_comm).trans sum_comm).trans ?_
  exact sum_comm

variable [Fintype V] [DecidableEq V] [NeZero b]

/-- The terms with a near neighbour. -/
theorem sum_near {w : ℕ} (hw : 0 < w) (P : (Fin (b+k) → V) → Pick b k → Prop)
    [∀ z S, Decidable (P z S)] (hP : ∀ z S, P z S → 0 < nearCount Λ w z S)
    (g : (Fin b → V) × (Fin k → V) → ℝ)
    (hg : ∀ x y c, g (x, fun i => y (Equiv.swap (target c) c i)) = g (x, y))
    (z : Fin (b+k) → V) :
    ∑ a, ∑ s, ∑ δ, ∑ q, nearPart Λ k w P a s z q * block Λ w a s δ g q =
      ∑ S : Pick b k, if P z S then Λ.coef z S * g (S.split z) else 0 := by
  have h1 (a : Fin b) (s : Fin 2) (δ : Fin 3) :
      ∑ q, nearPart Λ k w P a s z q * block Λ w a s δ g q = ∑ i : Pick b k × Fin k,
        (if P z i.1 ∧ i.1.lead (Λ.height ∘ z) = a ∧ slotOf i.2 = s ∧
          Close w (Λ.height (z (i.1.equiv (.inl (i.1.lead (Λ.height ∘ z))))))
            (Λ.height (z (i.1.equiv (.inr i.2)))) then Λ.coef z i.1 / nearCount Λ w z i.1 else 0) *
          block Λ w a s δ g (i.1.swapped (target i.2) i.2 z) := by
    rw [nearPart, gather_apply]
  simp only [h1]
  rw [sum_out, Fintype.sum_prod_type]
  refine sum_congr rfl fun S _ => ?_
  by_cases hS : P z S
  · rw [ite_eq_left hS]
    have h2 := hP z S hS
    have h3 (c : Fin k) : (∑ a, ∑ s, ∑ δ,
        (if P z S ∧ S.lead (Λ.height ∘ z) = a ∧ slotOf c = s ∧
          Close w (Λ.height (z (S.equiv (.inl (S.lead (Λ.height ∘ z))))))
            (Λ.height (z (S.equiv (.inr c)))) then Λ.coef z S / nearCount Λ w z S else 0) *
          block Λ w a s δ g (S.swapped (target c) c z)) =
        if Close w (Λ.height (z (S.equiv (.inl (S.lead (Λ.height ∘ z))))))
          (Λ.height (z (S.equiv (.inr c)))) then
            Λ.coef z S / nearCount Λ w z S * g (S.split z) else 0 := by
      rw [sum_eq_single (S.lead (Λ.height ∘ z)), sum_eq_single (slotOf c)]
      · by_cases hc : Close w (Λ.height (z (S.equiv (.inl (S.lead (Λ.height ∘ z))))))
          (Λ.height (z (S.equiv (.inr c))))
        · simp only [hS, hc, and_self, ite_true]
          rw [← mul_sum, Pick.swapped_apply]
          have h4 := sum_block Λ hw (S.lead (Λ.height ∘ z)) c g
            (fun a => z (S.equiv (.inl a))) (fun c => z (S.equiv (.inr c))) hc
          rw [h4]
          exact congrArg _ (hg _ (fun c => z (S.equiv (.inr c))) c)
        · simp only [hc, and_false, ite_false, zero_mul, sum_const_zero]
      · intro s _ hs
        simp only [Ne.symm hs, false_and, and_false, ite_false, zero_mul, sum_const_zero]
      · simp
      · intro a _ ha
        simp only [Ne.symm ha, false_and, and_false, ite_false, zero_mul, sum_const_zero]
      · simp
    simp only [h3]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    change (nearCount Λ w z S : ℝ) * _ = _
    rw [← mul_assoc, mul_div_cancel₀ _ (Nat.cast_pos.mpr h2).ne']
  · rw [ite_eq_right hS]
    simp only [hS, false_and, ite_false, zero_mul, sum_const_zero]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
