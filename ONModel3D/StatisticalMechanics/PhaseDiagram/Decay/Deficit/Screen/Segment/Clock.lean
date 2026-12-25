module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Tail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The exponential moment of a clock whose remaining part has a bounded conditional mean at
every time, and the tail of the martingale it governs. The weight need not be normalized.
See the section on short segments in non-gaussianity/positive/prune.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open Finset Report

variable {K : ℕ} {w : Record K → ℝ} {d v : Fin K → Record K → ℝ} {a β : ℝ}

/-- The remaining part of the clock has the conditional mean at most `a` at every time. -/
def Brief (w : Record K → ℝ) (v : Fin K → Record K → ℝ) (a : ℝ) : Prop :=
  ∀ k ≤ K, ∀ ξ, ∑ ξ' ∈ block k ξ, w ξ' * (∑ i, v i ξ' - partialSum v k ξ') ≤
    a * ∑ ξ' ∈ block k ξ, w ξ'

theorem exp_mul_le {x S W : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hS : 0 ≤ S) (h : S ≤ 2 * a * W) :
    Real.exp ((2 * a)⁻¹ * x) * (S - x * W) ≤ S := by
  have h1 : S - x * W ≤ S * (1 - (2 * a)⁻¹ * x) := by
    have h2 : (2 * a)⁻¹ * S ≤ W := by rwa [inv_mul_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hx]
  have h3 : 1 - (2 * a)⁻¹ * x ≤ Real.exp (-((2 * a)⁻¹ * x)) := by
    linarith [Real.add_one_le_exp (-((2 * a)⁻¹ * x))]
  calc _ ≤ Real.exp ((2 * a)⁻¹ * x) * (S * Real.exp (-((2 * a)⁻¹ * x))) := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_left h3 hS)
    _ = S := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- One report does not increase the exponential weight of the clock. -/
theorem Brief.step (h : Brief w v a) (hw : ∀ ξ, 0 ≤ w ξ) (hv : ∀ i : Fin K, Known i.val (v i))
    (h0 : ∀ i ξ, 0 ≤ v i ξ) (ha : 0 < a) (i : Fin K) (ξ : Record K) :
    ∑ ξ' ∈ block i.val ξ, w ξ' * (Real.exp ((2 * a)⁻¹ * partialSum v (i.val + 1) ξ') *
        (a + (∑ j, v j ξ' - partialSum v (i.val + 1) ξ'))) ≤
      ∑ ξ' ∈ block i.val ξ, w ξ' * (Real.exp ((2 * a)⁻¹ * partialSum v i.val ξ') *
        (a + (∑ j, v j ξ' - partialSum v i.val ξ'))) := by
  set S := ∑ ξ' ∈ block i.val ξ, w ξ' * (a + (∑ j, v j ξ' - partialSum v i.val ξ')) with hS
  set W := ∑ ξ' ∈ block i.val ξ, w ξ' with hW
  set c := Real.exp ((2 * a)⁻¹ * partialSum v i.val ξ) with hc
  have h1 : ∀ ξ' ∈ block i.val ξ, partialSum v i.val ξ' = partialSum v i.val ξ ∧
      v i ξ' = v i ξ := fun ξ' h' => by
    have h2 := (mem_block.mp h').symm
    exact ⟨known_partialSum (fun j hj => (hv j).mono hj.le) _ _ h2, hv i _ _ h2⟩
  have h2 : 0 ≤ S := Finset.sum_nonneg fun ξ' _ => mul_nonneg (hw ξ') <| by
    have := partialSum_mono h0 i.isLt.le ξ'
    rw [partialSum_top] at this
    linarith
  have h3 : S ≤ 2 * a * W := by
    have h4 : S = a * W + ∑ ξ' ∈ block i.val ξ, w ξ' * (∑ j, v j ξ' - partialSum v i.val ξ') := by
      rw [hS, hW, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ξ' _ => by ring
    linarith [h i.val i.isLt.le ξ]
  have h5 : ∑ ξ' ∈ block i.val ξ, w ξ' * (Real.exp ((2 * a)⁻¹ * partialSum v i.val ξ') *
      (a + (∑ j, v j ξ' - partialSum v i.val ξ'))) = c * S := by
    rw [hS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ξ' h' => by rw [(h1 ξ' h').1, ← hc]; ring
  have h6 : ∑ ξ' ∈ block i.val ξ, w ξ' * (Real.exp ((2 * a)⁻¹ * partialSum v (i.val + 1) ξ') *
      (a + (∑ j, v j ξ' - partialSum v (i.val + 1) ξ'))) =
      c * (Real.exp ((2 * a)⁻¹ * v i ξ) * (S - v i ξ * W)) := by
    rw [hS, hW, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ' h' => ?_
    rw [partialSum_succ, (h1 ξ' h').1, (h1 ξ' h').2, mul_add (2 * a)⁻¹, Real.exp_add, ← hc]
    ring
  rw [h5, h6]
  exact mul_le_mul_of_nonneg_left (exp_mul_le ha (h0 i ξ) h2 h3) (Real.exp_pos _).le

/-- The exponential moment of a clock. -/
theorem Brief.exponential (h : Brief w v a) (hw : ∀ ξ, 0 ≤ w ξ)
    (hv : ∀ i : Fin K, Known i.val (v i)) (h0 : ∀ i ξ, 0 ≤ v i ξ) (ha : 0 < a) :
    ∑ ξ, w ξ * Real.exp ((2 * a)⁻¹ * ∑ i, v i ξ) ≤ 2 * ∑ ξ, w ξ := by
  have h1 (k : ℕ) (hk : k ≤ K) : ∑ ξ, w ξ * (Real.exp ((2 * a)⁻¹ * partialSum v k ξ) *
      (a + (∑ j, v j ξ - partialSum v k ξ))) ≤ 2 * a * ∑ ξ, w ξ := by
    induction k with
    | zero =>
      have h2 := h 0 (Nat.zero_le K) fun _ => true
      simp only [block_zero, partialSum_zero, sub_zero] at h2
      simp only [partialSum_zero, mul_zero, Real.exp_zero, one_mul, sub_zero, mul_add,
        Finset.sum_add_distrib, ← Finset.sum_mul]
      linarith
    | succ k ih =>
      exact (sum_le_of_block (h.step hw hv h0 ha ⟨k, hk⟩)).trans (ih (Nat.le_of_succ_le hk))
  have h3 := h1 K le_rfl
  simp only [partialSum_top, sub_self, add_zero, ← mul_assoc, ← Finset.sum_mul] at h3
  nlinarith

theorem exp_half_le (y z : ℝ) : Real.exp ((y + z) / 2) ≤ (Real.exp y + Real.exp z) / 2 := by
  have h1 (x : ℝ) : Real.exp x = Real.exp (x / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [h1 y, h1 z, add_div, Real.exp_add]
  linarith [two_mul_le_add_sq (Real.exp (y / 2)) (Real.exp (z / 2))]

theorem sum_halt_le (h0 : ∀ i ξ, 0 ≤ v i ξ) (t : ℝ) (ξ : Record K) :
    ∑ i, halt d t v i ξ ≤ ∑ i, v i ξ := Finset.sum_le_sum fun i _ => by
  unfold halt
  split_ifs
  · exact le_rfl
  · exact h0 i ξ

open scoped Classical in
/-- The maximal tail of a martingale governed by a brief clock. -/
theorem brief_tail (h : Bounded w d v (2 * β)) (hf : Brief w v (β ^ 2)) (hβ : 0 < β) (t : ℝ) :
    ∑ ξ with ∃ k ≤ K, t ≤ partialSum d k ξ, w ξ ≤
      3 / 2 * Real.exp (-(t / (4 * β))) * ∑ ξ, w ξ := by
  have h1 := (h.halt t).exponential (θ := (2 * β)⁻¹) (by positivity)
    (inv_mul_cancel₀ (by positivity)).le
  have h2 := hf.exponential h.weight h.known h.nonneg (by positivity)
  have h3 (ξ : Record K) : Real.exp ((2 * β)⁻¹ * partialSum (halt d t d) K ξ / 2) ≤
      (Real.exp ((2 * β)⁻¹ * partialSum (halt d t d) K ξ -
        (2 * β)⁻¹ ^ 2 * ∑ i, halt d t v i ξ) +
          Real.exp ((2 * β ^ 2)⁻¹ * ∑ i, v i ξ)) / 2 := by
    have h4 : (2 * β)⁻¹ ^ 2 * ∑ i, halt d t v i ξ ≤ (2 * β ^ 2)⁻¹ * ∑ i, v i ξ := by
      have h5 : (2 * β)⁻¹ ^ 2 ≤ (2 * β ^ 2)⁻¹ := by
        rw [inv_pow]
        exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg β])
      have h6 : 0 ≤ ∑ i, v i ξ := Finset.sum_nonneg fun i _ => h.nonneg i ξ
      exact (mul_le_mul_of_nonneg_left (sum_halt_le h.nonneg t ξ) (by positivity)).trans
        (mul_le_mul_of_nonneg_right h5 h6)
    refine le_trans (Real.exp_le_exp.mpr ?_) (exp_half_le _ _)
    linarith
  rw [Finset.sum_filter]
  calc _ ≤ ∑ ξ, Real.exp (-(t / (4 * β))) *
        (w ξ * Real.exp ((2 * β)⁻¹ * partialSum (halt d t d) K ξ / 2)) := by
        refine Finset.sum_le_sum fun ξ _ => ?_
        have hw := h.weight ξ
        split_ifs with hξ
        · obtain ⟨k, -, h6⟩ := hξ
          obtain ⟨l, -, h8, h9⟩ := exists_halt h6
          rw [h9, mul_left_comm, ← Real.exp_add]
          refine le_mul_of_one_le_right hw (Real.one_le_exp ?_)
          have h10 : t / (4 * β) = (2 * β)⁻¹ * t / 2 := by
            field_simp
            norm_num
          have h11 : (2 * β)⁻¹ * t ≤ (2 * β)⁻¹ * partialSum d l ξ :=
            mul_le_mul_of_nonneg_left h8 (by positivity)
          linarith
        · positivity
    _ ≤ Real.exp (-(t / (4 * β))) * ((∑ ξ, w ξ + 2 * ∑ ξ, w ξ) / 2) := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        refine (Finset.sum_le_sum fun ξ _ =>
          mul_le_mul_of_nonneg_left (h3 ξ) (h.weight ξ)).trans ?_
        simp only [mul_div_assoc', mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
        linarith
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
