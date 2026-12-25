module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Update
public import Mathlib.Algebra.BigOperators.Intervals

/-! The merging theorem for arbitrary data, theorem A of
research/phase-diagram/work/deficit-merge.md. The value of the start is bounded by the values at
the end of the last layer and the errors of the layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant

open Finset MeasureTheory Function

variable {ι Ω 𝒰 : Type} [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}

namespace Tower

variable {S : Tower ι Ω μ} [Fintype ι] {H : Finset ι} {start : 𝒰 → ι → Ω → ℝ} {A : ℝ}
  {j e e' : ℕ} {s : State ι} {D : Dress ι Ω 𝒰}

theorem Valid.weaken (V : S.Valid H start A j e e' s D) {f f' : ℕ} (hf : f ≤ e) (hf' : f' ≤ e') :
    S.Valid H start A j f f' s D := { V with entry := fun i => (V.entry i).weaken hf hf' }

theorem Valid.next (V : S.Valid H start A j 0 0 s D) (hS : S.Good) :
    S.Valid H start A (j+1) 2 2 s D := { V with entry := fun i => (V.entry i).next hS }

theorem weight_pos (hS : S.Good) (s : State ι) : 0 < S.weight s := by
  exact mul_pos (prod_pos fun l _ => pow_pos (pay_pos hS l) _) (prod_pos fun i _ => hS.size_pos _)

theorem weight_time_le (hS : S.Good) {s : State ι} {r : ι → ℕ} (h : ∀ i, s.time i ≤ r i) :
    S.weight ⟨s.blocks, r, s.edge⟩ ≤ S.weight s :=
  mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => (hS.size_pos _).le)
    fun i _ => hS.size_anti (h i)) (prod_nonneg fun l _ => (pow_pos (pay_pos hS l) _).le)

/-- The error of one step in the layer `j` for states of the weight `w`. -/
def error (S : Tower ι Ω μ) [Fintype 𝒰] (a : 𝒰 → ℝ) (A : ℝ) (j : ℕ) (w : ℝ) : ℝ :=
  (∑ u, |a u|) * (S.drift j * (S.unit ^ S.label * (A * w)))

omit [Fintype ι] in
theorem drift_nonneg (hS : S.Good) (j : ℕ) : 0 ≤ S.drift j := by
  have := drift_ge hS j
  have := S.tail_pos j
  linarith

omit [Fintype ι] in
theorem error_mono (hS : S.Good) [Fintype 𝒰] (a : 𝒰 → ℝ) (hA : 0 ≤ A) {w w' : ℝ} (h : w ≤ w') :
    S.error a A j w ≤ S.error a A j w' := by
  have h1 := drift_nonneg hS j
  have h2 := one_pos.trans_le hS.unit_one
  have h3 : 0 ≤ ∑ u, |a u| := sum_nonneg fun _ _ => abs_nonneg _
  unfold error
  gcongr

omit [Fintype ι] in
theorem error_nonneg (hS : S.Good) [Fintype 𝒰] (a : 𝒰 → ℝ) (hA : 0 ≤ A) {w : ℝ} (h : 0 ≤ w) :
    0 ≤ S.error a A j w := by
  have h1 := drift_nonneg hS j
  have h2 := one_pos.trans_le hS.unit_one
  have h3 : 0 ≤ ∑ u, |a u| := sum_nonneg fun _ _ => abs_nonneg _
  unfold error
  positivity

variable [IsProbabilityMeasure μ] [Fintype 𝒰] {a : 𝒰 → ℝ}

/-- The update of a set of free labels. -/
theorem Valid.renew_many (V : S.Valid H start A j 2 0 s D) (hS : S.Good) (hA : 0 ≤ A) (hj : 1 ≤ j)
    (hJ : j ≤ S.last) (U : Finset ι) (hU : ∀ i ∈ U, State.Free S.frame j s i) :
    ∃ D' : Dress ι Ω 𝒰, S.Valid H start A j 2 0 ⟨s.blocks, fun i => if i ∈ U then j else s.time i,
      s.edge⟩ D' ∧ |value μ S.model.move S.extra a s.blocks D -
        value μ S.model.move S.extra a s.blocks D'| ≤ #U * S.error a A j (S.weight s) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨D, by simpa using V, by simp⟩
  | insert i U hi ih =>
    obtain ⟨D', V', h'⟩ := ih fun k hk => hU k (mem_insert_of_mem hk)
    obtain ⟨C, hC, hiC, hf⟩ := hU i (mem_insert_self i U)
    have k1 := V'.renew hS hj hJ hC hiC
    have k2 := V'.renew_value hS hj hJ hC hiC hf a
    refine ⟨S.renewDress j D' i, ?_, ?_⟩
    · convert k1 using 1
      refine State.ext rfl (funext fun k => ?_) rfl
      by_cases e : k = i
      · subst e; simp [State.renew]
      · simp [State.renew, e]
    · rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have h3 : S.weight ⟨s.blocks, fun i => if i ∈ U then j else s.time i, s.edge⟩ ≤
          S.weight s := weight_time_le hS fun k => by
        split_ifs
        · exact (V.entry k).time
        · exact le_rfl
      exact (abs_sub_le _ _ _).trans (add_le_add h' (k2.trans (error_mono hS a hA h3)))

theorem Valid.update (V : S.Valid H start A j 2 0 s D) (hS : S.Good) (hA : 0 ≤ A) (hj : 1 ≤ j)
    (hJ : j ≤ S.last) : ∃ D' : Dress ι Ω 𝒰, S.Valid H start A j 0 0 (s.update S.frame j) D' ∧
      |value μ S.model.move S.extra a s.blocks D - value μ S.model.move S.extra a s.blocks D'| ≤
        S.label * S.error a A j (S.weight s) := by
  classical
  obtain ⟨D', V', h⟩ := V.renew_many (a := a) hS hA hj hJ (univ.filter (State.Free S.frame j s))
    fun i hi => (mem_filter.1 hi).2
  refine ⟨D', ?_, h.trans (mul_le_mul_of_nonneg_right ?_
    (error_nonneg hS a hA (weight_pos hS s).le))⟩
  · convert V'.weaken (Nat.zero_le _) le_rfl using 1
    refine State.ext rfl (funext fun k => ?_) rfl
    simp [State.update]
  · have h1 : (univ.filter (State.Free S.frame j s)).map .some ⊆ s.blocks.biUnion id := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hk
      obtain ⟨C, hC, hiC, -⟩ := (mem_filter.1 hi).2
      exact mem_biUnion.2 ⟨C, hC, hiC⟩
    have h2 := (card_le_card h1).trans (card_biUnion_le.trans V.card_sum)
    rw [card_map] at h2
    exact_mod_cast h2

/-- Theorem A: the value of the start is at most the values at the end of the last layer and
the errors, multiplied with the number of branches. -/
theorem merge_bound (hS : S.Good) (hA : 0 ≤ A) {j₀ : ℕ} (hj₀ : j₀ ≤ S.last) {s₀ : State ι}
    {D₀ : Dress ι Ω 𝒰} (V₀ : S.Valid H start A j₀ 0 0 s₀ D₀)
    (hH : ∀ t s C f g, Reach S.frame j₀ S.last s₀ t s → t < S.last →
      Close S.frame (t+1) s C f g → f ∉ H ∧ g ∉ H)
    {W : ℕ → ℝ} (hW : ∀ t s, Reach S.frame j₀ S.last s₀ t s → S.weight s ≤ W t) {T : ℝ}
    (hT : ∀ (s : State ι) (D : Dress ι Ω 𝒰), Reach S.frame j₀ S.last s₀ S.last s →
      S.Valid H start A S.last 0 0 s D → |value μ S.model.move S.extra a s.blocks D| ≤ T) :
    |value μ S.model.move S.extra a s₀.blocks D₀| ≤ branch s₀ *
      (T + ∑ t ∈ Ico j₀ S.last, 2 * S.label * S.error a A (t+1) (W t)) := by
  set R : ℕ → ℝ := fun t => T + ∑ t ∈ Ico t S.last, 2 * S.label * S.error a A (t+1) (W t) with hR
  have hb (s : State ι) : (1:ℝ) ≤ branch s := by exact_mod_cast branch_pos s
  suffices h : ∀ n t, t + n = S.last → ∀ (s : State ι) (D : Dress ι Ω 𝒰),
      Reach S.frame j₀ S.last s₀ t s → S.Valid H start A t 0 0 s D →
        |value μ S.model.move S.extra a s.blocks D| ≤ branch s * R t from
    h (S.last - j₀) j₀ (by omega) s₀ D₀ .start V₀
  intro n
  induction n with
  | zero =>
    intro t ht s D hs V
    obtain rfl : t = S.last := by omega
    have h := hT s D hs V
    have h0 := (abs_nonneg _).trans h
    simp only [hR, Ico_self, sum_empty, add_zero]
    exact h.trans (le_mul_of_one_le_left h0 (hb s))
  | succ n ih =>
    intro t ht s D hs V
    have hlt : t < S.last := by omega
    set E := S.error a A (t+1) (W t)
    have hE : 0 ≤ E := error_nonneg hS a hA ((weight_pos hS s).le.trans (hW t s hs))
    have hRt : R t = R (t+1) + 2 * S.label * E := by
      simp only [hR]
      rw [sum_eq_sum_Ico_succ_bot hlt]; ring
    suffices h : ∀ n (s : State ι) (D : Dress ι Ω 𝒰), order s ≤ n →
        Reach S.frame j₀ S.last s₀ t s → S.Valid H start A (t+1) 2 2 s D →
          |value μ S.model.move S.extra a s.blocks D| ≤ branch s * (R (t+1) + (n + S.label) * E) by
      have h1 : order s ≤ S.label :=
        (sum_le_sum fun C _ => Nat.sub_le _ _).trans V.card_sum
      refine (h S.label s D h1 hs (V.next hS)).trans_eq ?_
      rw [hRt]; ring
    have stay (s : State ι) (D : Dress ι Ω 𝒰) (hs : Reach S.frame j₀ S.last s₀ t s)
        (V : S.Valid H start A (t+1) 2 2 s D) (hc : ∀ C f g, ¬ Close S.frame (t+1) s C f g) :
        |value μ S.model.move S.extra a s.blocks D| ≤ branch s * (R (t+1) + S.label * E) := by
      obtain ⟨D', V', h'⟩ := (V.weaken le_rfl (Nat.zero_le 2)).update (a := a) hS hA
        (Nat.succ_le_succ (Nat.zero_le t)) hlt
      have h1 := ih (t+1) (by omega) _ D' (.next hs hlt hc) V'
      have h2 := h'.trans (mul_le_mul_of_nonneg_left (error_mono hS a hA (hW t s hs))
        (Nat.cast_nonneg _))
      have h3 := abs_sub_abs_le_abs_sub (value μ S.model.move S.extra a s.blocks D)
        (value μ S.model.move S.extra a s.blocks D')
      change |value μ S.model.move S.extra a s.blocks D'| ≤ branch s * R (t+1) at h1
      have h4 : S.label * E ≤ branch s * (S.label * E) :=
        le_mul_of_one_le_left (by positivity) (hb s)
      rw [mul_add]
      linarith
    intro m
    induction m with
    | zero =>
      intro s D ho hs V
      rw [Nat.cast_zero, zero_add]
      refine stay s D hs V fun C f g c => ?_
      have h1 := sum_block (fun B => #B - 1) c
      have h2 := c.rest_card
      unfold order at ho
      omega
    | succ m im =>
      intro s D ho hs V
      by_cases hc : ∃ C f g, Close S.frame (t+1) s C f g
      · obtain ⟨C, f, g, c⟩ := hc
        obtain ⟨hf, hg⟩ := hH t s C f g hs hlt c
        have herr : (∑ u, |a u|) * (12 * S.tail (t+1) * (S.unit ^ S.label * (A * S.weight s))) ≤
            E := by
          refine le_trans ?_ (error_mono hS a hA (hW t s hs))
          have h2 := one_pos.trans_le hS.unit_one
          have h3 : 0 ≤ ∑ u, |a u| := sum_nonneg fun _ _ => abs_nonneg _
          have h4 := (weight_pos hS s).le
          have h5 := drift_ge hS (t+1)
          unfold error
          gcongr
        set X := R (t+1) + (m + S.label) * E
        have hX : R (t+1) + ((m + 1 : ℕ) + S.label) * E = X + E := by push_cast; ring
        have hEb : E ≤ branch s * E := le_mul_of_one_le_left hE (hb s)
        rw [hX, mul_add]
        by_cases hr : State.rest C f g = ∅
        · have h1 := im _ _ (by have := order_last c; omega) (.step hs hlt (.last c hr))
            (V.last hS hlt c hf hg hr)
          have h2 := (V.near_last hS c hr a).trans herr
          have h3 := abs_sub_abs_le_abs_sub (value μ S.model.move S.extra a s.blocks D)
            (value μ S.model.move S.extra a (s.last (t+1) C).blocks (S.lastDress (t+1) s D f g))
          have h4 : (branch (s.last (t+1) C) : ℝ) ≤ branch s := by exact_mod_cast branch_last c hr
          have h5 : 0 ≤ X := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h1)
            (one_pos.trans_le (hb _))
          have h6 := mul_le_mul_of_nonneg_right h4 h5
          linarith
        · have h1 := im _ _ (by have := order_merge V.family c; omega)
            (.step hs hlt (.merge c hr)) (V.merge hS hlt c hf hg hr)
          have h1' (U) (hU : U ∈ State.parts C f g) :
              |value μ S.model.move S.extra a (s.split (t+1) C f g U).blocks
                (S.splitDress (t+1) s D f g)| ≤ branch (s.split (t+1) C f g U) * X := im _ _
            (by have := order_split V.family c hU; omega) (.step hs hlt (.split c hU))
            (V.split hS hlt c hf hg hU)
          have h2 := (V.near_more hS c hr a).trans herr
          have h3 := abs_sub_abs_le_abs_sub (value μ S.model.move S.extra a s.blocks D)
            (value μ S.model.move S.extra a (s.merge (t+1) C f).blocks (S.mergeDress (t+1) s D f g) -
              ∑ U ∈ State.parts C f g, value μ S.model.move S.extra a
                (s.split (t+1) C f g U).blocks (S.splitDress (t+1) s D f g))
          have h4 := abs_sub (value μ S.model.move S.extra a (s.merge (t+1) C f).blocks
            (S.mergeDress (t+1) s D f g)) (∑ U ∈ State.parts C f g, value μ S.model.move S.extra a
              (s.split (t+1) C f g U).blocks (S.splitDress (t+1) s D f g))
          have h5 := (abs_sum_le_sum_abs (fun U => value μ S.model.move S.extra a
            (s.split (t+1) C f g U).blocks (S.splitDress (t+1) s D f g)) _).trans (sum_le_sum h1')
          have h6 : 0 ≤ X := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h1)
            (one_pos.trans_le (hb _))
          have h7 : ((branch (s.merge (t+1) C f) : ℝ) + ∑ U ∈ State.parts C f g,
              (branch (s.split (t+1) C f g U) : ℝ)) ≤ branch s := by
            exact_mod_cast branch_sum V.family c hr
          have h8 := mul_le_mul_of_nonneg_right h7 h6
          rw [add_mul, sum_mul] at h8
          linarith
      · refine (stay s D hs V fun C f g c => hc ⟨C, f, g, c⟩).trans
          (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (hb s)))
        have h1 : (0:ℝ) ≤ (m + 1 : ℕ) * E := by positivity
        linarith

end Tower

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant
end
