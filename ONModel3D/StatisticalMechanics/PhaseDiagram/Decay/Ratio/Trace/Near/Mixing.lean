module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Near.Exchange

/-! Two groups of windows whose mutual two-point functions are small. The table of the two
groups differs from the product of the two tables by a power of the size of the mutual
two-point functions, from large-charge/labelexchange.md (1) alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace

open MeasureTheory
open Duration (Window windowed two windowed_nonneg)

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Two groups of positive windows `P`, `P'` and negative windows `M`, `M'`. All two-point
functions are at most `K`, and at most `K ε` between the two groups. -/
structure Split (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (K ε : ℝ)
    (P P' M M' : Multiset Window) : Prop where
  positive : ∀ v ∈ P + P', 0 ≤ v
  negative : ∀ v ∈ M + M', 0 ≤ v
  pair : ∀ v ∈ P + P', ∀ w ∈ M + M', two i j ν v w ≤ K
  left : ∀ v ∈ P, ∀ w ∈ M', two i j ν v w ≤ K * ε
  right : ∀ v ∈ P', ∀ w ∈ M, two i j ν v w ≤ K * ε

variable {K ε : ℝ} {P P' M M' Q Q' L L' : Multiset Window}

theorem Split.mono (s : Split i j ν K ε P P' M M') (h1 : Q ≤ P) (h2 : Q' ≤ P') (h3 : L ≤ M)
    (h4 : L' ≤ M') : Split i j ν K ε Q Q' L L' where
  positive v hv := s.positive v (Multiset.mem_of_le (add_le_add h1 h2) hv)
  negative v hv := s.negative v (Multiset.mem_of_le (add_le_add h3 h4) hv)
  pair v hv w hw := s.pair v (Multiset.mem_of_le (add_le_add h1 h2) hv) w
    (Multiset.mem_of_le (add_le_add h3 h4) hw)
  left v hv w hw := s.left v (Multiset.mem_of_le h1 hv) w (Multiset.mem_of_le h4 hw)
  right v hv w hw := s.right v (Multiset.mem_of_le h2 hv) w (Multiset.mem_of_le h3 hw)

theorem Split.swap (s : Split i j ν K ε P P' M M') : Split i j ν K ε P' P M' M where
  positive := by simpa only [add_comm P' P] using s.positive
  negative := by simpa only [add_comm M' M] using s.negative
  pair := by simpa only [add_comm P' P, add_comm M' M] using s.pair
  left := s.right
  right := s.left

/-- One step of the removal, with a bound of the two-point functions. -/
theorem pivot_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {W : Window} {l : ℕ} {B : ℝ}
    (hP : ∀ v ∈ P, 0 ≤ v) (hW : 0 ≤ W) (hM : ∀ v ∈ M, 0 ≤ v) (hc : P.card = M.card + 1)
    (hl : P.card ≤ l) (hB : ∀ a Q, P = a ::ₘ Q → two i j ν a W * windowed i j ν Q M ≤ B) :
    windowed i j ν P (W ::ₘ M) ≤ (l:ℝ) ^ 2 * B := by
  obtain ⟨a, Q, he, hle⟩ := pivot h hij hP hW hM hc
  have hQ : ∀ v ∈ a ::ₘ Q, 0 ≤ v := he ▸ hP
  have h0 : 0 ≤ two i j ν a W * windowed i j ν Q M :=
    mul_nonneg (windowed_nonneg h hij (by simpa using hQ a (Multiset.mem_cons_self _ _))
      (by simpa using hW)) (windowed_nonneg h hij (fun v hv => hQ v (Multiset.mem_cons_of_mem hv)) hM)
  refine hle.trans (mul_le_mul ?_ (hB a Q he) h0 (by positivity))
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl) 2

/-- A table is bounded by the number of complete pairings. -/
theorem table_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hK : 1 ≤ K) {l : ℕ} (hl : 1 ≤ l)
    (hP : ∀ v ∈ P, 0 ≤ v) (hM : ∀ v ∈ M, 0 ≤ v) (hc : P.card ≤ l)
    (hp : ∀ v ∈ P, ∀ w ∈ M, two i j ν v w ≤ K) :
    windowed i j ν P M ≤ ((l:ℝ) ^ 2 * K) ^ P.card := by
  have hl1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hB : 0 ≤ (l:ℝ) ^ 2 * K := by positivity
  induction M using Multiset.induction_on generalizing P with
  | empty =>
    by_cases h0 : P.card = 0
    · rw [Multiset.card_eq_zero.mp h0]
      simp
    · rw [Duration.windowed_unbalanced h hij (by simpa using h0)]
      positivity
  | cons W M ih =>
    by_cases h0 : P.card = (W ::ₘ M).card
    · rw [Multiset.card_cons] at h0
      have hM' := fun v hv => hM v (Multiset.mem_cons_of_mem hv)
      have hB' : ∀ a Q, P = a ::ₘ Q → two i j ν a W * windowed i j ν Q M ≤
          K * ((l:ℝ) ^ 2 * K) ^ (P.card - 1) := by
        rintro a Q rfl
        rw [Multiset.card_cons, Nat.add_sub_cancel]
        have hQ := fun v hv => hP v (Multiset.mem_cons_of_mem hv)
        refine mul_le_mul (hp a (Multiset.mem_cons_self _ _) W (Multiset.mem_cons_self _ _))
          (ih hQ hM' ?_ fun v hv w hw => hp v (Multiset.mem_cons_of_mem hv) w
            (Multiset.mem_cons_of_mem hw)) (windowed_nonneg h hij hQ hM') (by linarith)
        rw [Multiset.card_cons] at hc
        omega
      refine (pivot_le h hij hP (hM W (Multiset.mem_cons_self _ _)) hM' h0 hc hB').trans_eq ?_
      obtain ⟨m, hm⟩ : ∃ m, P.card = m + 1 := ⟨_, h0⟩
      rw [hm, Nat.add_sub_cancel, pow_succ]
      ring
    · rw [Duration.windowed_unbalanced h hij h0]
      positivity

/-- A table with unequal numbers in the first group is small. -/
theorem Split.off (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hK : 1 ≤ K) (h0 : 0 ≤ ε)
    {l : ℕ} (hl : 1 ≤ l) (n : ℕ) (s : Split i j ν K ε P P' M M') (hn : (P + P').card = n)
    (hc : n ≤ l) (hP : P.card ≠ M.card) :
    windowed i j ν (P + P') (M + M') ≤ ε * ((l:ℝ) ^ 2 * K) ^ n := by
  have hl1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hB : 0 ≤ (l:ℝ) ^ 2 * K := by positivity
  induction n generalizing P P' M M' with
  | zero =>
    rw [Duration.windowed_unbalanced h hij]
    · positivity
    · rw [hn, Multiset.card_add]
      rw [Multiset.card_add] at hn
      omega
  | succ n ih =>
    by_cases hb : (P + P').card = (M + M').card
    swap
    · rw [Duration.windowed_unbalanced h hij hb]
      positivity
    -- the two groups play the same part
    have key : ∀ {P P' M M' : Multiset Window}, Split i j ν K ε P P' M M' →
        (P + P').card = n + 1 → P.card ≠ M.card → (P + P').card = (M + M').card → M ≠ 0 →
          windowed i j ν (P + P') (M + M') ≤ ε * ((l:ℝ) ^ 2 * K) ^ (n + 1) := by
      intro P P' M M' s hn hP hb hM
      obtain ⟨W, hW⟩ := Multiset.exists_mem_of_ne_zero hM
      obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem hW
      rw [Multiset.cons_add, Multiset.card_cons] at hb
      have hN : ∀ v ∈ W ::ₘ (M + M'), 0 ≤ v := by simpa only [Multiset.cons_add] using s.negative
      have hN' : ∀ v ∈ M + M', 0 ≤ v := fun v hv => hN v (Multiset.mem_cons_of_mem hv)
      have hpos {S : Multiset Window} (hS : S ≤ P + P') : 0 ≤ windowed i j ν S (M + M') :=
        windowed_nonneg h hij (fun v hv => s.positive v (Multiset.mem_of_le hS hv)) hN'
      rw [Multiset.cons_add]
      refine (pivot_le h hij s.positive (hN W (Multiset.mem_cons_self _ _)) hN' hb (hn.le.trans hc)
        (B := K * (ε * ((l:ℝ) ^ 2 * K) ^ n)) fun a Q hQ => ?_).trans_eq (by rw [pow_succ]; ring)
      have ha : a ∈ P + P' := hQ ▸ Multiset.mem_cons_self _ _
      have hQP : Q ≤ P + P' := hQ ▸ Multiset.le_cons_self _ _
      have hQc : Q.card = n := by
        have := congrArg Multiset.card hQ
        rw [Multiset.card_cons, hn] at this
        omega
      rcases Multiset.mem_add.mp ha with ha | ha
      · obtain ⟨P, rfl⟩ := Multiset.exists_cons_of_mem ha
        have hQ' : Q = P + P' := by
          rw [Multiset.cons_add] at hQ
          exact ((Multiset.cons_inj_right a).mp hQ).symm
        subst hQ'
        refine mul_le_mul (s.pair a (by simp) W (by simp)) (ih (s.mono (Multiset.le_cons_self _ _)
          le_rfl (Multiset.le_cons_self _ _) le_rfl) hQc (by omega) ?_) (hpos hQP) (by linarith)
        simpa using hP
      · have h1 := table_le h hij hK hl (fun v hv => s.positive v (Multiset.mem_of_le hQP hv)) hN'
          (by omega) fun v hv w hw => s.pair v (Multiset.mem_of_le hQP hv) w (by
            rw [Multiset.cons_add]; exact Multiset.mem_cons_of_mem hw)
        rw [hQc] at h1
        refine (mul_le_mul (s.right a ha W hW) h1 (hpos hQP) (by positivity)).trans_eq (by ring)
    by_cases hM : M = 0
    · have hM' : M' ≠ 0 := by
        rintro rfl
        rw [hM, hn] at hb
        simp at hb
      rw [add_comm P P', add_comm M M']
      refine key s.swap (by rwa [add_comm]) ?_ (by rwa [add_comm P' P, add_comm M' M]) hM'
      rw [Multiset.card_add, Multiset.card_add] at hb
      omega
    · exact key s hn hP hb hM

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace
end
