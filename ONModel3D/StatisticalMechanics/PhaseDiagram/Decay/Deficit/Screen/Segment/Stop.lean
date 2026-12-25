module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Segment.Maximal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Segment.Clock
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Adjoint
import Mathlib.Tactic.Linarith

/-! The posterior means of a function on a segment of steps, stopped when the posterior mean of
its square exceeds a level: bounded martingale differences governed by a brief clock. See the
section on short segments in non-gaussianity/positive/prune.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {V Ω : Type} {K k k₁ k₂ : ℕ} [MeasurableSpace Ω] {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} {ξ ξ' : Record K} {F : Ω → ℝ} {u Λ β : ℝ}

/-- The step `i` lies in the segment and the square of `F` has kept a small posterior mean. -/
def Calm (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (F : Ω → ℝ) (k₁ k₂ : ℕ) (Λ : ℝ)
    (i : ℕ) (ξ : Record K) : Prop :=
  k₁ ≤ i ∧ i < k₂ ∧ ∀ l, k₁ ≤ l → l ≤ i → P.cond q μ l (fun _ ω => F ω ^ 2) ξ ≤ Λ

theorem calm_congr {i : ℕ} (h : Same i ξ ξ') :
    Calm P q μ F k₁ k₂ Λ i ξ ↔ Calm P q μ F k₁ k₂ Λ i ξ' :=
  and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun l => forall₂_congr
    fun _ hl => by rw [P.known_cond ξ ξ' (h.mono hl)]

/-- The increment of the posterior mean. -/
def change (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (F : Ω → ℝ) (i : Fin K)
    (ξ : Record K) : ℝ :=
  P.cond q μ (i.val + 1) (fun _ => F) ξ - P.cond q μ i.val (fun _ => F) ξ

open scoped Classical in
/-- A summand of the steps before the stopping. -/
def calmed (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (F : Ω → ℝ) (k₁ k₂ : ℕ) (Λ : ℝ)
    (v : Fin K → Record K → ℝ) (i : Fin K) (ξ : Record K) : ℝ :=
  if Calm P q μ F k₁ k₂ Λ i.val ξ then v i ξ else 0

theorem calmed_block (v : Fin K → Record K → ℝ) (i : Fin K) (h : ξ' ∈ block i.val ξ) :
    (Calm P q μ F k₁ k₂ Λ i.val ξ → calmed P q μ F k₁ k₂ Λ v i ξ' = v i ξ') ∧
      (¬ Calm P q μ F k₁ k₂ Λ i.val ξ → calmed P q μ F k₁ k₂ Λ v i ξ' = 0) :=
  ⟨fun h' => ite_eq_left ((calm_congr (mem_block.mp h)).mp h'),
    fun h' => ite_eq_right fun h'' => h' ((calm_congr (mem_block.mp h)).mpr h'')⟩

theorem calmed_early (v : Fin K → Record K → ℝ) (h : k ≤ k₁) :
    partialSum (calmed P q μ F k₁ k₂ Λ v) k ξ = 0 := Finset.sum_eq_zero fun i hi =>
  ite_eq_right fun h' => by
    have h1 := (mem_filter.mp hi).2
    have h2 := h'.1
    omega

open scoped Classical in
theorem known_calmed {v : Fin K → Record K → ℝ} {i : Fin K} (hk : i.val ≤ k)
    (h : Known k (v i)) : Known k (calmed P q μ F k₁ k₂ Λ v i) := fun ξ ξ' hs =>
  ite_congr (propext (calm_congr (hs.mono hk))) (fun _ => h ξ ξ' hs) fun _ => rfl

theorem rest_eq (v : Fin K → Record K → ℝ) (k : ℕ) (ξ : Record K) :
    ∑ i, v i ξ - partialSum v k ξ = ∑ i : Fin K with k ≤ i.val, v i ξ := by
  rw [partialSum, ← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin K => i.val < k),
    add_sub_cancel_left]
  simp only [not_lt]

/-- As long as the segment stays calm the stopped sums are the changes of the posterior mean. -/
theorem partialSum_calmed (h₂ : k₂ ≤ K) (h : ∀ l, k₁ ≤ l → l ≤ k₂ →
    P.cond q μ l (fun _ ω => F ω ^ 2) ξ ≤ Λ) (hk : k₁ ≤ k) (hk' : k ≤ k₂) :
    partialSum (calmed P q μ F k₁ k₂ Λ (change P q μ F)) k ξ =
      P.cond q μ k (fun _ => F) ξ - P.cond q μ k₁ (fun _ => F) ξ := by
  induction k, hk using Nat.le_induction with
  | base => rw [calmed_early _ le_rfl, sub_self]
  | succ k hk ih =>
    have h1 : Calm P q μ F k₁ k₂ Λ k ξ := ⟨hk, hk', fun l hl hl' => h l hl (by omega)⟩
    rw [partialSum_step _ (by omega), ih (by omega), calmed, ite_eq_left h1, change]
    ring

variable [IsProbabilityMeasure μ]

theorem loss_self_nonneg (hq : Regular q μ) (i : Fin K) (ξ : Record K) :
    0 ≤ P.loss q μ F F i ξ := P.loss_nonneg hq i ξ (mul_self_nonneg _)

theorem change_sq_le (hq : Regular q μ) (hF : Integrable F μ) (i : Fin K) (ξ : Record K) :
    change P q μ F i ξ ^ 2 ≤ 4 * P.loss q μ F F i ξ := by
  have h1 := (factor_mem (P.nonneg i ξ) (P.le_half i ξ) (P.abs_signal_le hq i ξ) (ξ i)).1
  have h2 := P.loss_le (F := F) (G := F) hq i ξ (mul_self_nonneg _)
  have h3 := sign_mul_self (ξ i)
  rw [change, P.cond_step hq i hF, div_pow, div_le_iff₀ (by positivity)]
  have h4 : (P.gain i ξ * sign (ξ i) * P.cov q μ i.val F (q (P.site i)) ξ) ^ 2 =
      P.gain i ξ ^ 2 * (P.cov q μ i.val F (q (P.site i)) ξ *
        P.cov q μ i.val F (q (P.site i)) ξ) * (sign (ξ i) * sign (ξ i)) := by ring
  rw [h4, h3, mul_one]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h1 2)
    (loss_self_nonneg (P := P) (F := F) hq i ξ)]

theorem sum_change_sq (hq : Regular q μ) (hF : MemLp F 2 μ) (i : Fin K) (ξ : Record K) :
    ∑ ξ' ∈ block i.val ξ, prior P q μ ξ' * change P q μ F i ξ' ^ 2 =
      ∑ ξ' ∈ block i.val ξ, prior P q μ ξ' * P.loss q μ F F i ξ' := by
  have h1 : (univ.filter fun j : Fin K => i.val ≤ j.val ∧ j.val < i.val + 1) = {i} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
    omega
  have h2 := P.cond_change hq hF (Nat.le_succ i.val) i.isLt ξ
  rw [Nat.succ_eq_add_one, h1, Finset.sum_singleton] at h2
  rw [sum_prior_mul hq _ fun ξ => change P q μ F i ξ ^ 2, sum_prior_mul hq]
  exact congrArg (· * _) h2

/-- The stopped clock is brief. -/
theorem calmed_brief (hq : Regular q μ) (hF : MemLp F 2 μ) (h₂ : k₂ ≤ K) (hu : 0 ≤ u)
    (hΛ : 0 ≤ Λ) (h : ∀ l, k₁ ≤ l → l ≤ k₂ → ∀ ξ, P.cond q μ l (fun ξ _ =>
      (P.cond q μ k₂ (fun _ => F) ξ - P.cond q μ l (fun _ => F) ξ) ^ 2) ξ ≤
        u * P.cond q μ l (fun _ ω => F ω ^ 2) ξ) :
    Brief (prior P q μ) (calmed P q μ F k₁ k₂ Λ (P.loss q μ F F)) (u * Λ) := by
  have h1 (k : ℕ) (hk : k₁ ≤ k) (ξ : Record K) : ∑ ξ' ∈ block k ξ, prior P q μ ξ' *
      (∑ i, calmed P q μ F k₁ k₂ Λ (P.loss q μ F F) i ξ' -
        partialSum (calmed P q μ F k₁ k₂ Λ (P.loss q μ F F)) k ξ') ≤
          u * Λ * ∑ ξ' ∈ block k ξ, prior P q μ ξ' := by
    have hW := (sum_prior_pos (P := P) hq k ξ).le
    simp only [rest_eq]
    by_cases hc : Calm P q μ F k₁ k₂ Λ k ξ
    · have h2 : ∀ ξ' ∈ block k ξ, prior P q μ ξ' * ∑ i : Fin K with k ≤ i.val,
          calmed P q μ F k₁ k₂ Λ (P.loss q μ F F) i ξ' ≤ prior P q μ ξ' *
            ∑ i : Fin K with k ≤ i.val ∧ i.val < k₂, P.loss q μ F F i ξ' := fun ξ' _ => by
        refine mul_le_mul_of_nonneg_left ?_ (prior_nonneg hq ξ')
        rw [← Finset.filter_filter, Finset.sum_filter (fun i : Fin K => i.val < k₂)]
        refine Finset.sum_le_sum fun i _ => ?_
        unfold calmed
        split_ifs with h3 h4 h4
        · exact le_rfl
        · exact absurd h3.2.1 h4
        · exact loss_self_nonneg hq i ξ'
        · exact le_rfl
      refine (Finset.sum_le_sum h2).trans ?_
      rw [sum_prior_mul hq _ fun ξ => ∑ i : Fin K with k ≤ i.val ∧ i.val < k₂,
        P.loss q μ F F i ξ, P.cond_sum hq _ fun _ _ _ => integrable_const _,
        ← P.cond_change hq hF hc.2.1.le h₂]
      exact mul_le_mul_of_nonneg_right ((h k hk hc.2.1.le ξ).trans
        (mul_le_mul_of_nonneg_left (hc.2.2 k hk le_rfl) hu)) hW
    · rw [Finset.sum_eq_zero fun ξ' h' => ?_]
      · positivity
      · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi => ite_eq_right fun h3 => hc ?_)
        have h4 := (mem_filter.mp hi).2
        exact (calm_congr (mem_block.mp h')).mpr
          ⟨hk, h4.trans_lt h3.2.1, fun l hl hl' => h3.2.2 l hl (hl'.trans h4)⟩
  intro k _ ξ
  rcases le_total k₁ k with hk | hk
  · exact h1 k hk ξ
  · rw [Finset.mul_sum]
    refine block_le_of_block hk (fun ξ => ?_) ξ
    have h2 := h1 k₁ le_rfl ξ
    simp only [calmed_early _ le_rfl] at h2
    simpa only [calmed_early _ hk, ← Finset.mul_sum] using h2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
