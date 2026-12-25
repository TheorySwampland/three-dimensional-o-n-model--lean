module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Weight
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Change
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Dominate.Increase

/-! Tables of cumulants with some slots restricted to a set of sites, and the mean of the product of
two Appell tables without a report, slow/start.md (5). Every slot counts with one factor, a
restricted slot with a smaller one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start

open Finset
open Table.Partition Table.Partition.Series

variable {Ω V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

/-- The matrices of the slots: the weight `χ` in the marked slots. -/
def slots (χ : V → ℝ) (mark : J → Bool) (i : J) : V → V → ℝ :=
  diag fun v => if mark i then χ v else 1

/-- The factors of the slots. -/
def fac (t θ : ℝ) (mark : J → Bool) (i : J) : ℝ := if mark i then t * θ else t

/-- The number of the marked slots. -/
def marks (mark : J → Bool) : ℕ := #{i | mark i = true}

omit [DecidableEq J] in
theorem marks_part (mark : J → Bool) (A : Finset J) :
    marks (fun i : {i // i ∈ A} => mark i) ≤ marks mark := by
  classical
  refine card_le_card_of_injOn (fun i => i.1) (fun i hi => ?_) fun i _ k _ h => Subtype.ext h
  simpa using hi

omit [DecidableEq J] in
theorem marks_double (mark : J → Bool) : marks (Sum.elim mark mark) = 2 * marks mark := by
  classical
  unfold marks
  rw [card_filter, Fintype.sum_sum_type, card_filter, two_mul]
  rfl

/-- The cumulants are small: the second and the third order as matrices for every division of the
slots, the higher orders up to `m` in the square norm, for at most `k` marked slots. -/
structure Small (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (χ : V → ℝ) (t θ : ℝ) (m k : ℕ) : Prop where
  four : ∀ (J : Type) [Fintype J] [DecidableEq J], 2 ≤ Fintype.card J → Fintype.card J ≤ 3 →
    ∀ mark : J → Bool, marks mark ≤ k → ∀ (s : J → Prop) [DecidablePred s], (∃ i, s i) → (∃ i, ¬ s i) →
      Four (bend s (act (slots χ mark) (Tensor.joint E Q))) (∏ i, fac t θ mark i)
  high : ∀ (J : Type) [Fintype J] [DecidableEq J], 4 ≤ Fintype.card J → Fintype.card J ≤ m →
    ∀ mark : J → Bool, marks mark ≤ k → size (act (slots χ mark) (Tensor.joint E Q)) ≤ ∏ i, fac t θ mark i

omit [Fintype J] [DecidableEq J] in
theorem fac_nonneg {t θ : ℝ} (ht : 0 ≤ t) (hθ : 0 ≤ θ) (mark : J → Bool) (i : J) :
    0 ≤ fac t θ mark i := by unfold fac; split_ifs <;> positivity

theorem four_bound {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℝ} {c : ℝ} (h : Four M c) :
    Bound M c := by
  classical
  obtain ⟨h0, h1⟩ := four_iff.1 h
  exact bound_iff_top.2 ⟨h0, (Schatten.top_le_norm (by norm_num) _).trans h1⟩

theorem four_mono {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℝ} {c c' : ℝ} (h : Four M c)
    (hc : c ≤ c') : Four M c' := ⟨h.1.trans hc, h.2.trans (pow_le_pow_left₀ h.1 hc 2)⟩

/-- A block with slots on both sides, for any norm between the fourth and the square norm. -/
theorem Small.block {E : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ} {χ : V → ℝ} {t θ : ℝ} {m k : ℕ}
    (h : Small E Q χ t θ m k) (mark : J → Bool) (g : J → Bool) {A : Finset J}
    (hA : ¬ Within g A) (hm : #A ≤ m) (hk : marks mark ≤ k) :
    Four (bend (fun i : {i // i ∈ A} => g i.1 = true)
      (act (fun i : {i // i ∈ A} => slots χ mark i) (Tensor.joint E Q))) (∏ i ∈ A, fac t θ mark i) := by
  have hc : Fintype.card {i // i ∈ A} = #A := Fintype.card_coe A
  have hs : (∃ i : {i // i ∈ A}, g i.1 = true) ∧ ∃ i : {i // i ∈ A}, ¬ g i.1 = true := by
    unfold Within at hA
    push Not at hA
    obtain ⟨i, hi, l, hl, hil⟩ := hA
    cases h1 : g i <;> cases h2 : g l
    · exact absurd (h1.trans h2.symm) hil
    · exact ⟨⟨⟨l, hl⟩, h2⟩, ⟨i, hi⟩, by simp [h1]⟩
    · exact ⟨⟨⟨i, hi⟩, h1⟩, ⟨l, hl⟩, by simp [h2]⟩
    · exact absurd (h1.trans h2.symm) hil
  have h2 : 2 ≤ #A := by
    obtain ⟨⟨i, hi⟩, l, hl⟩ := hs
    rw [← hc]
    exact Fintype.one_lt_card_iff.2 ⟨i, l, fun e => hl (e ▸ hi)⟩
  have e : ∏ i : {i // i ∈ A}, fac t θ (fun i : {i // i ∈ A} => mark i) i = ∏ i ∈ A, fac t θ mark i :=
    prod_coe_sort A (fac t θ mark)
  rcases Nat.lt_or_ge 3 #A with h3 | h3
  · have h4 := h.high {i // i ∈ A} (by omega) (by omega) (fun i => mark i)
      ((marks_part mark A).trans hk)
    rw [e] at h4
    exact four_mono (isCross_four.bending _ _) h4
  · have h4 := h.four {i // i ∈ A} (by omega) (by omega) (fun i => mark i)
      ((marks_part mark A).trans hk) (fun i => g i.1 = true) hs.1 hs.2
    rwa [e] at h4

omit [Fintype J] [DecidableEq V] in
/-- The Appell tables have no means. -/
theorem appell_unit {E : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ} (hE : LinearOn E Q) (h1 : E (fun _ => 1) = 1)
    (M : J → V → V → ℝ) (A : Finset J) : size (act (fun i : {i // i ∈ A} => M i)
      fun x : {i // i ∈ A} → V => E (removed (fun _ => True) E Q x)) = if A = ∅ then 1 else 0 := by
  split_ifs with hA
  · subst hA
    have : IsEmpty {i // i ∈ (∅ : Finset J)} := ⟨fun i => absurd i.2 (notMem_empty _)⟩
    simp [size, act, removed_empty, h1]
  · have hne : Nonempty {i // i ∈ A} := by
      obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.1 hA
      exact ⟨⟨i, hi⟩⟩
    have e1 : (fun x : {i // i ∈ A} → V => E (removed (fun _ => True) E Q x)) = fun _ => 0 := by
      funext x
      rw [← appell_eq]
      exact mean_appell (hE _ x) h1
    have e2 : act (fun i : {i // i ∈ A} => M i) (fun _ => (0:ℝ)) = fun _ => 0 := by
      funext x; simp [act]
    rw [e1, e2]
    simp [size]

/-- The mean of the product of two Appell tables in the state which removes the cumulants. -/
theorem Small.appell_gram {E : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ} {χ : V → ℝ} {t θ : ℝ} {m k : ℕ}
    (h : Small E Q χ t θ m k) (ht : 0 ≤ t) (hθ : 0 ≤ θ) (hE : LinearOn E Q) (h1 : E (fun _ => 1) = 1)
    (mark : J → Bool) (hm : 2 * Fintype.card J ≤ m)
    (hk : 2 * marks mark ≤ k) :
    Bound (bend (fun j : J ⊕ J => j.isLeft = true)
      (act (slots χ (Sum.elim mark mark)) (pairMean (fun _ => True) E Q E)))
        ((2 * Fintype.card J : ℝ) ^ (2 * Fintype.card J) * (∏ i, fac t θ mark i) ^ 2) := by
  have hf := fac_nonneg ht hθ (Sum.elim mark mark)
  have hcard : Fintype.card (J ⊕ J) = 2 * Fintype.card J := by rw [Fintype.card_sum]; ring
  have z := isCross_bound.gram_act (I := J) (I' := J) (fun _ => True) E Q (E' := E)
    (fun x => (hE : LinearOn E Q) (J ⊕ J) x) (slots χ (Sum.elim mark mark))
    (c := fun A => ∏ i ∈ A, fac t θ (Sum.elim mark mark) i) fun A w _ =>
      four_bound (h.block (Sum.elim mark mark) Sum.isLeft w ((card_le_univ A).trans (by omega))
        ((marks_double mark).trans_le hk))
  refine z.mono ?_
  rw [sum_eq_single_of_mem ∅ (mem_univ _)]
  · rw [appell_unit hE h1, ite_eq_left rfl, one_mul, compl_empty]
    refine (expo_le (w := fac t θ (Sum.elim mark mark)) fun A _ _ => ?_).trans (le_of_eq ?_)
    · have := prod_nonneg fun i (_ : i ∈ A) => hf i
      unfold cross level cut
      split_ifs <;> exact ⟨by first | exact this | exact le_rfl, by first | exact le_rfl | exact this⟩
    · rw [card_univ, hcard, Fintype.prod_sum_type]
      change _ * ((∏ i, fac t θ mark i) * ∏ i, fac t θ mark i) = _
      push_cast; ring
  · intro A _ hA
    rw [appell_unit hE h1, ite_eq_right hA, zero_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start
end
