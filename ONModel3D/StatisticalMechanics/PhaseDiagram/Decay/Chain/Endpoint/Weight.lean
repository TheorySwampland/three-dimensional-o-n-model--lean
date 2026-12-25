module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Settled

/-! The weights of the scales: uniform weights on the marks between the largest and the
smallest scale, and the law of the larger one of two different marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Finset

variable {n m : ℕ} {w : Fin n → ℝ} {W : Fin n → Fin n → ℝ}

/-- The uniform weights. -/
def evenly (m : ℕ) : Fin (m + 2) → ℝ := Fin.cons 0 (Fin.snoc (fun _ : Fin m => 1 / (m:ℝ)) 0)

theorem evenly_zero (m : ℕ) : evenly m 0 = 0 := rfl

theorem evenly_last (m : ℕ) : evenly m (Fin.last (m + 1)) = 0 := by
  rw [← Fin.succ_last,evenly,Fin.cons_succ,Fin.snoc_last]

theorem evenly_cases (m : ℕ) (k : Fin (m + 2)) : evenly m k = 0 ∨ evenly m k = 1 / (m:ℝ) := by
  refine Fin.cases (.inl rfl) (fun k => ?_) k
  rw [evenly,Fin.cons_succ]
  refine Fin.lastCases (.inl (by rw [Fin.snoc_last])) (fun k => .inr (by rw [Fin.snoc_castSucc])) k

theorem evenly_nonneg (m : ℕ) (k : Fin (m + 2)) : 0 ≤ evenly m k := by
  rcases evenly_cases m k with h | h <;> rw [h]
  positivity

theorem evenly_le (m : ℕ) (k : Fin (m + 2)) : evenly m k ≤ 1 / (m:ℝ) := by
  rcases evenly_cases m k with h | h <;> rw [h]
  positivity

theorem evenly_sum (hm : 1 ≤ m) : ∑ k, evenly m k = 1 := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  simp only [evenly]
  rw [Fin.sum_cons,Fin.sum_snoc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

/-- The weight of `j` as the smaller index of two different ones. -/
def firstly (w : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ k, ∑ l, if k ≠ l ∧ min k l = j then w k * w l else 0

theorem firstly_nonneg (hw : ∀ k, 0 ≤ w k) (j : Fin n) : 0 ≤ firstly w j :=
  sum_nonneg fun k _ => sum_nonneg fun l _ => by
    split_ifs
    · exact mul_nonneg (hw k) (hw l)
    · exact le_rfl

theorem firstly_sum (w : Fin n → ℝ) (V : Fin n → ℝ) : ∑ j, firstly w j * V j =
    ∑ k, ∑ l, if k ≠ l then w k * w l * V (min k l) else 0 := by
  simp only [firstly,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  by_cases hkl : k = l
  · simp [hkl]
  · simp only [ne_eq,hkl,not_false_eq_true,true_and,ite_true,ite_mul,zero_mul,sum_ite_eq,mem_univ]

theorem firstly_mass (hw : ∀ k, 0 ≤ w k) (h1 : ∑ k, w k = 1) : ∑ j, firstly w j ≤ 1 := by
  have h2 := firstly_sum w fun _ => 1
  simp only [mul_one] at h2
  rw [h2]
  calc _ ≤ ∑ k, ∑ l, w k * w l := sum_le_sum fun k _ => sum_le_sum fun l _ => by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (hw k) (hw l)
    _ = 1 := by
        simp only [← mul_sum,h1,mul_one]

theorem firstly_le (hw : ∀ k, 0 ≤ w k) (h1 : ∑ k, w k = 1) (j : Fin n) : firstly w j ≤ 2 * w j := by
  calc firstly w j ≤ ∑ k, ∑ l, ((if k = j then w j * w l else 0) + if l = j then w k * w j else 0) := by
        refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
        have h3 : 0 ≤ if k = j then w j * w l else 0 := by
          split_ifs
          · exact mul_nonneg (hw j) (hw l)
          · exact le_rfl
        have h4 : 0 ≤ if l = j then w k * w j else 0 := by
          split_ifs
          · exact mul_nonneg (hw k) (hw j)
          · exact le_rfl
        split_ifs at * with h2 h5 h6 h6
        all_goals first
          | linarith
          | (rcases min_choice k l with h7 | h7
             · rw [h7] at h2
               exact absurd h2.2 (by assumption)
             · rw [h7] at h2
               exact absurd h2.2 (by assumption))
          | (subst_vars; linarith)
    _ = 2 * w j := by
        simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
        rw [sum_comm]
        simp only [sum_ite_eq',mem_univ,ite_true,← mul_sum,← sum_mul,h1]
        ring

/-- A symmetric sum over ordered pairs. -/
theorem sum_ordered {a : Fin n → Fin n → ℝ} (h : ∀ k l, a k l = a l k) :
    ∑ k, ∑ l, (if k < l then 2 * a k l else 0) = ∑ k, ∑ l, if k ≠ l then a k l else 0 := by
  have h1 : ∑ k, ∑ l, (if k < l then a k l else 0) = ∑ k, ∑ l, if l < k then a k l else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [h]
  have h2 : ∑ k, ∑ l, (if k ≠ l then a k l else 0) =
      ∑ k, ∑ l, (if k < l then a k l else 0) + ∑ k, ∑ l, if l < k then a k l else 0 := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rcases lt_trichotomy k l with h3 | h3 | h3
    · simp [h3,h3.ne,h3.not_gt]
    · simp [h3]
    · simp [h3,h3.ne',h3.not_gt]
  rw [h2,← h1,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

/-- One more mark with a small weight. -/
theorem sum_extra (hW : ∀ k l, W k l = W l k) {r : Fin n → ℝ} {o : Fin n} (ho : r o = 0) (t : ℝ) :
    ∑ k, ∑ l, (if k ≠ l then (r k + if k = o then t else 0) * (r l + if l = o then t else 0) * W k l
      else 0) = ∑ k, ∑ l, (if k ≠ l then r k * r l * W k l else 0) + 2 * t * ∑ k, r k * W k o := by
  have h1 (k l : Fin n) : (if k ≠ l then (r k + if k = o then t else 0) *
      (r l + if l = o then t else 0) * W k l else 0) = (if k ≠ l then r k * r l * W k l else 0) +
        ((if l = o then t * (r k * W k o) else 0) + if k = o then t * (r l * W l o) else 0) := by
    by_cases hkl : k = l
    · subst hkl
      by_cases hk : k = o
      · subst hk
        simp [ho]
      · simp [hk]
    · by_cases hk : k = o
      · subst hk
        have hl : l ≠ k := fun h => hkl h.symm
        simp only [ne_eq,hkl,not_false_eq_true,ite_true,hl,ite_false,ho]
        rw [hW k l]
        ring
      · by_cases hl : l = o
        · subst hl
          simp only [ne_eq,hkl,not_false_eq_true,ite_true,ite_false,ho]
          ring
        · simp only [ne_eq,hkl,not_false_eq_true,ite_true,hk,hl,ite_false]
          ring
  simp only [h1,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  rw [sum_comm (f := fun k l => if k = o then t * (r l * W l o) else 0)]
  simp only [sum_ite_eq',mem_univ,ite_true,← mul_sum]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
