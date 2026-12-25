module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Tree
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

/-! The exponential inequality and the maximal tail of martingale differences on the
tree of reports. The weight need not be normalized and may vanish.
The tail part of non-gaussianity/positive/change.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open Finset

variable {K : ℕ} {w : Record K → ℝ} {d u : Fin K → Record K → ℝ} {b θ s level : ℝ}

/-- Bounded martingale differences with a predictable bound `u` of the variance. -/
structure Bounded (w : Record K → ℝ) (d u : Fin K → Record K → ℝ) (b : ℝ) : Prop where
  weight : ∀ ξ, 0 ≤ w ξ
  difference : Difference w d
  bound : ∀ i ξ, |d i ξ| ≤ b
  known : ∀ i : Fin K, Known i.val (u i)
  nonneg : ∀ i ξ, 0 ≤ u i ξ
  variance : ∀ (i : Fin K) ξ, ∑ ξ' ∈ block i.val ξ, w ξ' * d i ξ' ^ 2 ≤
    ∑ ξ' ∈ block i.val ξ, w ξ' * u i ξ'

theorem partialSum_mono (hu : ∀ i ξ, 0 ≤ u i ξ) {k l : ℕ} (hkl : k ≤ l) (ξ : Record K) :
    partialSum u k ξ ≤ partialSum u l ξ :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => by simp only [mem_filter_univ] at hi ⊢; lia) fun i _ _ => hu i ξ

theorem exp_le_square {x : ℝ} (h : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le h)).2]

/-- One report does not increase the exponential weight. -/
theorem Bounded.step (h : Bounded w d u b) (hθ : 0 ≤ θ) (hb : θ * b ≤ 1) (i : Fin K)
    (ξ : Record K) :
    ∑ ξ' ∈ block i.val ξ, w ξ' * Real.exp (θ * partialSum d (i.val + 1) ξ' -
        θ ^ 2 * partialSum u (i.val + 1) ξ') ≤
      ∑ ξ' ∈ block i.val ξ, w ξ' * Real.exp (θ * partialSum d i.val ξ' -
        θ ^ 2 * partialSum u i.val ξ') := by
  set c := Real.exp (θ * partialSum d i.val ξ - θ ^ 2 * partialSum u i.val ξ) with hc
  have h1 : ∀ ξ' ∈ block i.val ξ, partialSum d i.val ξ' = partialSum d i.val ξ ∧
      partialSum u i.val ξ' = partialSum u i.val ξ ∧ u i ξ' = u i ξ := fun ξ' h' => by
    have h2 := (mem_block.mp h').symm
    exact ⟨known_partialSum (fun j hj => (h.difference.known j).mono hj) _ _ h2,
      known_partialSum (fun j hj => (h.known j).mono hj.le) _ _ h2, h.known i _ _ h2⟩
  have h2 : ∑ ξ' ∈ block i.val ξ, w ξ' * Real.exp (θ * partialSum d i.val ξ' -
      θ ^ 2 * partialSum u i.val ξ') = (∑ ξ' ∈ block i.val ξ, w ξ') * c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ξ' h' => by rw [(h1 ξ' h').1, (h1 ξ' h').2.1]
  have h3 : ∀ ξ' ∈ block i.val ξ, w ξ' * Real.exp (θ * partialSum d (i.val + 1) ξ' -
      θ ^ 2 * partialSum u (i.val + 1) ξ') ≤
      c * Real.exp (-(θ ^ 2 * u i ξ)) * (w ξ' + θ * (w ξ' * d i ξ') +
        θ ^ 2 * (w ξ' * d i ξ' ^ 2)) := fun ξ' h' => by
    have h4 : θ * partialSum d (i.val + 1) ξ' - θ ^ 2 * partialSum u (i.val + 1) ξ' =
        (θ * partialSum d i.val ξ - θ ^ 2 * partialSum u i.val ξ) + -(θ ^ 2 * u i ξ) +
          θ * d i ξ' := by
      rw [partialSum_succ, partialSum_succ, (h1 ξ' h').1, (h1 ξ' h').2.1, (h1 ξ' h').2.2]
      ring
    have h5 : |θ * d i ξ'| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hθ]
      exact (mul_le_mul_of_nonneg_left (h.bound i ξ') hθ).trans hb
    rw [h4, Real.exp_add, Real.exp_add, ← hc]
    have h6 := mul_le_mul_of_nonneg_left (exp_le_square h5)
      (mul_nonneg (h.weight ξ') (by positivity : 0 ≤ c * Real.exp (-(θ ^ 2 * u i ξ))))
    linarith
  have h7 : ∑ ξ' ∈ block i.val ξ, w ξ' * d i ξ' = 0 := h.difference.centred i ξ
  have h8 : ∑ ξ' ∈ block i.val ξ, w ξ' * d i ξ' ^ 2 ≤ (∑ ξ' ∈ block i.val ξ, w ξ') * u i ξ := by
    refine (h.variance i ξ).trans_eq ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ξ' h' => by rw [(h1 ξ' h').2.2]
  have h9 : 0 ≤ ∑ ξ' ∈ block i.val ξ, w ξ' := Finset.sum_nonneg fun ξ' _ => h.weight ξ'
  rw [h2]
  refine (Finset.sum_le_sum h3).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, h7]
  have h10 : Real.exp (-(θ ^ 2 * u i ξ)) * (1 + θ ^ 2 * u i ξ) ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_one₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (θ ^ 2 * u i ξ)]
  calc _ ≤ c * Real.exp (-(θ ^ 2 * u i ξ)) * ((∑ ξ' ∈ block i.val ξ, w ξ') + θ * 0 +
        θ ^ 2 * ((∑ ξ' ∈ block i.val ξ, w ξ') * u i ξ)) := by gcongr
    _ = (∑ ξ' ∈ block i.val ξ, w ξ') * c *
        (Real.exp (-(θ ^ 2 * u i ξ)) * (1 + θ ^ 2 * u i ξ)) := by ring
    _ ≤ (∑ ξ' ∈ block i.val ξ, w ξ') * c * 1 := by gcongr
    _ = _ := mul_one _

/-- The exponential inequality for bounded martingale differences. -/
theorem Bounded.exponential (h : Bounded w d u b) (hθ : 0 ≤ θ) (hb : θ * b ≤ 1) :
    ∑ ξ, w ξ * Real.exp (θ * partialSum d K ξ - θ ^ 2 * ∑ i, u i ξ) ≤ ∑ ξ, w ξ := by
  have h1 (k : ℕ) (hk : k ≤ K) : ∑ ξ, w ξ * Real.exp (θ * partialSum d k ξ -
      θ ^ 2 * partialSum u k ξ) ≤ ∑ ξ, w ξ := by
    induction k with
    | zero => simp [partialSum_zero]
    | succ k ih =>
      exact (sum_le_of_block (h.step hθ hb ⟨k, hk⟩)).trans (ih (Nat.le_of_succ_le hk))
  simpa only [partialSum_top u] using h1 K le_rfl

open scoped Classical in
/-- The summand `v` as long as the martingale has not reached the level. -/
def halt (d : Fin K → Record K → ℝ) (level : ℝ) (v : Fin K → Record K → ℝ) (i : Fin K)
    (ξ : Record K) : ℝ :=
  if ∀ j ≤ i.val, partialSum d j ξ < level then v i ξ else 0

theorem known_halt (hd : ∀ i : Fin K, Known (i.val + 1) (d i)) (i : Fin K) {ξ ξ' : Record K}
    (h : Same i.val ξ ξ') : (∀ j ≤ i.val, partialSum d j ξ < level) ↔
      ∀ j ≤ i.val, partialSum d j ξ' < level := by
  refine forall₂_congr fun j hj => ?_
  rw [known_partialSum (fun l hl => (hd l).mono hl) ξ ξ' (h.mono hj)]

/-- Stopping at a level keeps the hypotheses. -/
theorem Bounded.halt (h : Bounded w d u b) (level : ℝ) :
    Bounded w (halt d level d) (halt d level u) b := by
  have h1 (v : Fin K → Record K → ℝ) (i : Fin K) (ξ : Record K) : ∀ ξ' ∈ block i.val ξ,
      Report.halt d level v i ξ' =
        if ∀ j ≤ i.val, partialSum d j ξ < level then v i ξ' else 0 := fun ξ' h' => by
    rw [Report.halt]
    simp only [known_halt h.difference.known i (mem_block.mp h')]
  refine ⟨h.weight, ⟨fun i ξ ξ' hs => ?_, fun i ξ => ?_⟩, fun i ξ => ?_, fun i ξ ξ' hs => ?_,
    fun i ξ => ?_, fun i ξ => ?_⟩
  · rw [h1 d i ξ ξ' (mem_block.mpr (hs.mono i.val.le_succ)), h1 d i ξ ξ self_mem_block,
      h.difference.known i ξ ξ' hs]
  · rw [Finset.sum_congr rfl fun ξ' h' => by rw [h1 d i ξ ξ' h']]
    split_ifs
    · exact h.difference.centred i ξ
    · simp
  · rw [Report.halt]
    split_ifs
    · exact h.bound i ξ
    · simpa using (abs_nonneg _).trans (h.bound i ξ)
  · rw [h1 u i ξ ξ' (mem_block.mpr hs), h1 u i ξ ξ self_mem_block, h.known i ξ ξ' hs]
  · rw [Report.halt]
    split_ifs <;> [exact h.nonneg i ξ; exact le_rfl]
  · refine (Finset.sum_congr rfl fun ξ' h' => congrArg (w ξ' * · ^ 2)
      (h1 d i ξ ξ' h')).trans_le (le_of_le_of_eq ?_
        (Finset.sum_congr rfl fun ξ' h' => congrArg (w ξ' * ·) (h1 u i ξ ξ' h')).symm)
    split_ifs
    · exact h.variance i ξ
    · simp

/-- The stopped sums are the sums at the first time above the level. -/
theorem exists_halt {ξ : Record K} {k : ℕ} (h : level ≤ partialSum d k ξ) :
    ∃ l ≤ k, level ≤ partialSum d l ξ ∧
      ∀ v : Fin K → Record K → ℝ, partialSum (halt d level v) K ξ = partialSum v l ξ := by
  classical
  have h1 : ∃ l, level ≤ partialSum d l ξ := ⟨k, h⟩
  have h2 : Nat.find h1 ≤ k := Nat.find_min' h1 h
  refine ⟨Nat.find h1, h2, Nat.find_spec h1, fun v => ?_⟩
  have h3 (i : Fin K) : (∀ j ≤ i.val, partialSum d j ξ < level) ↔ i.val < Nat.find h1 := by
    simp only [Nat.lt_find_iff, not_le]
  rw [partialSum_top, partialSum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by rw [halt]; simp only [h3]

open scoped Classical in
/-- The maximal tail with a predictable bound of the variance. -/
theorem Bounded.tail (h : Bounded w d u b) (hl : 0 < level) (hs : 0 < s) :
    ∑ ξ with ∃ k ≤ K, level ≤ partialSum d k ξ ∧ partialSum u k ξ ≤ s, w ξ ≤
      Real.exp (-(level ^ 2 / (4 * s + 2 * b * level))) * ∑ ξ, w ξ := by
  have hw : 0 ≤ ∑ ξ, w ξ := Finset.sum_nonneg fun ξ _ => h.weight ξ
  rcases isEmpty_or_nonempty (Fin K) with hK | ⟨⟨i⟩⟩
  · rw [Finset.sum_eq_zero fun ξ hξ => ?_]
    · positivity
    · obtain ⟨k, -, h1, -⟩ := (mem_filter_univ _).mp hξ
      simp only [partialSum, Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty] at h1
      exact absurd h1 hl.not_ge
  have hb : 0 ≤ b := (abs_nonneg _).trans (h.bound i fun _ => true)
  set θ := level / (2 * s + b * level) with hθ
  have hp : 0 < 2 * s + b * level := by positivity
  have h1 : 0 ≤ θ := by positivity
  have h2 : θ * b ≤ 1 := by
    rw [hθ, div_mul_eq_mul_div, div_le_one hp]
    nlinarith
  have h3 : -(θ * level) + θ ^ 2 * s ≤ -(level ^ 2 / (4 * s + 2 * b * level)) := by
    have h4 : -(level ^ 2 / (4 * s + 2 * b * level)) - (-(θ * level) + θ ^ 2 * s) =
        b * level ^ 3 / (2 * (2 * s + b * level) ^ 2) := by
      rw [hθ, show 4 * s + 2 * b * level = 2 * (2 * s + b * level) by ring]
      field_simp
      ring
    linarith [show 0 ≤ b * level ^ 3 / (2 * (2 * s + b * level) ^ 2) by positivity]
  have h4 := (h.halt level).exponential h1 h2
  have h5 : ∑ ξ with ∃ k ≤ K, level ≤ partialSum d k ξ ∧ partialSum u k ξ ≤ s, w ξ ≤
      Real.exp (-(θ * level) + θ ^ 2 * s) * ∑ ξ, w ξ *
        Real.exp (θ * partialSum (Report.halt d level d) K ξ -
          θ ^ 2 * ∑ i, Report.halt d level u i ξ) := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ _ => ?_
    split_ifs with hξ
    · obtain ⟨k, -, h6, h7⟩ := hξ
      obtain ⟨l, hlk, h8, h9⟩ := exists_halt h6
      rw [← partialSum_top, h9, h9, mul_left_comm, ← Real.exp_add]
      refine le_mul_of_one_le_right (h.weight ξ) (Real.one_le_exp ?_)
      linarith [mul_le_mul_of_nonneg_left h8 h1, mul_le_mul_of_nonneg_left
        ((partialSum_mono h.nonneg hlk ξ).trans h7) (sq_nonneg θ)]
    · have := h.weight ξ
      positivity
  calc _ ≤ _ := h5
    _ ≤ Real.exp (-(θ * level) + θ ^ 2 * s) * ∑ ξ, w ξ := by gcongr
    _ ≤ _ := by gcongr

theorem Bounded.neg (h : Bounded w d u b) : Bounded w (fun i ξ => -d i ξ) u b where
  weight := h.weight
  difference := ⟨fun i => (h.difference.known i).comp _, fun i ξ => by
    simpa using h.difference.centred i ξ⟩
  bound i ξ := by simpa using h.bound i ξ
  known := h.known
  nonneg := h.nonneg
  variance i ξ := by simpa using h.variance i ξ

open scoped Classical in
/-- The two-sided maximal tail. -/
theorem Bounded.abs_tail (h : Bounded w d u b) (hl : 0 < level) (hs : 0 < s) :
    ∑ ξ with ∃ k ≤ K, level ≤ |partialSum d k ξ| ∧ partialSum u k ξ ≤ s, w ξ ≤
      2 * Real.exp (-(level ^ 2 / (4 * s + 2 * b * level))) * ∑ ξ, w ξ := by
  have h1 (k : ℕ) (ξ : Record K) :
      partialSum (fun i ξ => -d i ξ) k ξ = -partialSum d k ξ := by simp [partialSum]
  have h2 := h.tail hl hs
  have h3 := h.neg.tail hl hs
  simp only [h1] at h3
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun ξ hξ => ?_) fun ξ _ _ => h.weight ξ).trans
    ((le_add_of_nonneg_right (Finset.sum_nonneg fun ξ _ => h.weight ξ)).trans_eq
      Finset.sum_union_inter |>.trans ((add_le_add h2 h3).trans_eq (by ring)))
  obtain ⟨k, hk, h7, h8⟩ := (mem_filter_univ _).mp hξ
  rw [Finset.mem_union, mem_filter_univ, mem_filter_univ]
  exact (le_abs.mp h7).imp (fun h9 => ⟨k, hk, h9, h8⟩) fun h9 => ⟨k, hk, h9, h8⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
