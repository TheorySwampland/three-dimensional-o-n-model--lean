module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Weighted

/-! Local inequalities on a still intact box may be inserted after
the real entrance step, including the radius of the active vertex.
The target set need not lie inside the stopping box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open MeasureTheory
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q : I → ℝ} {a : I} {hit : I → Prop}

abbrev Entry (hit : I → Prop) := Cut hit (fun _ => True)

structure Entered (q : I → ℝ) (hit : I → Prop) (j : I) (r : I → ℝ) : Prop where
  inside : hit j
  adjacent : ∃ i, ¬hit i ∧ g.jump i j ≠ 0
  nonnegative : 0 ≤ r
  decrease : r ≤ q
  intact : ∀ i, hit i → r i = q i

def row (q : I → ℝ) (a : I) (T : Finset I) (V : I → List I → ℝ≥0∞) :=
  ∑ b ∈ T, tested g q a b (V b)

theorem row_measurable (a : I) (T : Finset I) (V : I → List I → ℝ≥0∞) :
    Measurable fun t : History I => row g (t 0) a T V :=
  Finset.measurable_sum T fun b _ => (measurable_tested g a b (V b)).comp
    (show Measurable (fun t : History I => t 0) from measurable_pi_apply 0)

theorem cut_le (q : I → ℝ) (a : I) (T : Finset I) (W V : I → List I → ℝ≥0∞)
    (P : Entry hit → ℝ≥0∞)
    (h : ∀ b ∈ T, ∀ p v, P p * V b (p.val.2::v) ≤ W b (Cut.word p v)) :
    (∑' p, P p * arrival g q a p.val.2 p.val.1
      (fun t => row g (t 0) p.val.2 T V)) ≤ row g q a T W := by
  have ht : (∑ b ∈ T, ∑' w, W b w * ordinary g q a b w) =
      ∑' w, ∑ b ∈ T, W b w * ordinary g q a b w :=
    (Summable.tsum_finsetSum (f := fun b w => W b w * ordinary g q a b w)
      (fun _ _ => CompleteLattice.summable)).symm
  refine le_trans ?_ (le_trans (tsum_comp_le_tsum_of_injective
    (Cut.injective (hit := hit) (good := fun _ => True))
    (fun w => ∑ b ∈ T, W b w * ordinary g q a b w)) ht.ge)
  rw [tsum_prod']
  refine tsum_le_tsum fun p => ?_
  have hm (b) : Measurable (fun t : History I => tested g (t 0) p.val.2 b (V b)) :=
    (measurable_tested g _ _ _).comp
      (show Measurable (fun t : History I => t 0) from measurable_pi_apply 0)
  unfold row
  rw [arrival_sum g T _ _ _ _ hm,Finset.mul_sum,Summable.tsum_finsetSum
    (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_le_sum fun b hb => ?_
  rw [← arrival_tested,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun v => ?_
  rw [← mul_assoc]
  exact mul_le_mul_left (h b hb p v) _

theorem arrival_compare (hq : 0 ≤ q) (ha : ¬hit a)
    (T S : Finset I) (V U : I → List I → ℝ≥0∞) (r : ℝ≥0∞)
    (h : ∀ j q', Entered g q hit j q' → row g q' j T V ≤ r * row g q' j S U)
    (p : Entry hit) :
    arrival g q a p.val.2 p.val.1 (fun t => row g (t 0) p.val.2 T V) ≤
      r * arrival g q a p.val.2 p.val.1 (fun t => row g (t 0) p.val.2 S U) := by
  by_cases hj : ∃ i, ¬hit i ∧ g.jump i p.val.2 ≠ 0
  · rw [← arrival_const_mul g _ _ _ _ _ (row_measurable g _ S U)]
    exact arrival_mono g hq fun t ht ht' hr =>
      h _ _ ⟨p.property.1,hj,ht,ht',fun i hi => hr i (fun hi' => p.property.2.1 _ hi' hi)⟩
  have hm (b) : Measurable (fun t : History I => tested g (t 0) p.val.2 b (V b)) :=
    (measurable_tested g _ _ _).comp
      (show Measurable (fun t : History I => t 0) from measurable_pi_apply 0)
  refine le_trans (le_of_eq ?_) zero_le
  unfold row
  rw [arrival_sum g T _ _ _ _ hm]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← arrival_tested]
  refine tsum_eq_zero_iff.mpr fun v => ?_
  rw [show ordinary g q a b (p.val.1 ++ p.val.2::v) = 0 by
    by_contra hn
    have hne : a ≠ p.val.2 := fun he => ha (he.symm ▸ p.property.1)
    obtain ⟨i,hi,he⟩ := ordinary_last_step hne hn
    exact hj ⟨i,p.property.2.1 _ hi,he⟩,mul_zero]

theorem row_compare (hq : 0 ≤ q) (ha : ¬hit a)
    (T S : Finset I) (ht : ∀ b ∈ T, hit b)
    (W V Z U : I → List I → ℝ≥0∞) (P : Entry hit → ℝ≥0∞) (r : ℝ≥0∞)
    (hw : ∀ b ∈ T, ∀ p v, W b (Cut.word p v) = P p * V b (p.val.2::v))
    (hz : ∀ b ∈ S, ∀ p v, P p * U b (p.val.2::v) ≤ Z b (Cut.word p v))
    (h : ∀ j q', Entered g q hit j q' → row g q' j T V ≤ r * row g q' j S U) :
    row g q a T W ≤ r * row g q a S Z := by
  rw [row,sum_price g q a T ht W V P hw]
  refine le_trans ?_ (mul_le_mul_right (cut_le g q a S Z U P hz) r)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun p => ?_
  rw [mul_left_comm r]
  exact mul_le_mul_right (arrival_compare g hq ha T S V U r h p) (P p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
