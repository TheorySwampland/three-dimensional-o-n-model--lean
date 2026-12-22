module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Support

/-! The same marked or unmarked continuation may be tested against
each prefix at a fixed arrival. The external factor is allowed to
depend on the entire spatial prefix, including its arrival vertex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open MeasureTheory
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q : I → ℝ} {a b : I} {hit good : I → Prop}

def tested (q : I → ℝ) (a b : I) (V : List I → ℝ≥0∞) :=
  ∑' w, V w * ordinary g q a b w

theorem tested_cons (q : I → ℝ) (a b : I) (V : List I → ℝ≥0∞) :
    tested g q a b V = ∑' w, V (a::w) * ordinary g q a b (a::w) := by
  rw [tested,tsum_list,ordinary,mul_zero,zero_add,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  intro i _ hi
  simp [ordinary,hi]

theorem measurable_tested (a b : I) (V : List I → ℝ≥0∞) :
    Measurable fun q => tested g q a b V :=
  Measurable.tsum fun w => (measurable_ordinary g a b w).const_mul _

theorem arrival_tested (q : I → ℝ) (a b j : I) (u : List I) (V : List I → ℝ≥0∞) :
    (∑' v, V (j::v) * ordinary g q a b (u ++ j::v)) =
      arrival g q a j u (fun t => tested g (t 0) j b V) := by
  let F := fun v (t : History I) => ordinary g (t 0) j b (j::v)
  have hm (v) : Measurable (F v) :=
    (measurable_ordinary g j b (j::v)).comp
      (show Measurable (fun t : History I => t 0) from measurable_pi_apply 0)
  simp_rw [tested_cons]
  rw [arrival_tsum g q a j u (F := fun v t => V (j::v) * F v t)
    (fun v => (hm v).const_mul _)]
  exact tsum_congr fun v => by rw [ordinary_split,arrival_const_mul _ _ _ _ _ _ (hm v)]

theorem split_price (q : I → ℝ) (a b : I) (hb : hit b)
    (W V : List I → ℝ≥0∞) (P : Cut hit (fun _ => True) → ℝ≥0∞)
    (h : ∀ p v, W (Cut.word p v) = P p * V (p.val.2::v)) :
    tested g q a b W =
      ∑' p, P p * arrival g q a p.val.2 p.val.1 (fun t => tested g (t 0) p.val.2 b V) := by
  unfold tested
  have hs (w) (h : W w * ordinary g q a b w ≠ 0) :=
    ordinary_first g q (right_ne_zero_of_mul h) hb
  rw [Cut.supported _ hs]
  refine tsum_congr fun p => ?_
  simp_rw [h p,mul_assoc,ENNReal.tsum_mul_left]
  exact congrArg (P p * ·) (arrival_tested g q a b p.val.2 p.val.1 V)

theorem sum_price (q : I → ℝ) (a : I) (T : Finset I) (ht : ∀ b ∈ T, hit b)
    (W V : I → List I → ℝ≥0∞) (P : Cut hit (fun _ => True) → ℝ≥0∞)
    (h : ∀ b ∈ T, ∀ p v, W b (Cut.word p v) = P p * V b (p.val.2::v)) :
    (∑ b ∈ T, tested g q a b (W b)) = ∑' p, P p *
      arrival g q a p.val.2 p.val.1 (fun t => ∑ b ∈ T, tested g (t 0) p.val.2 b (V b)) := by
  have hm (j b : I) : Measurable (fun t : History I => tested g (t 0) j b (V b)) :=
    (measurable_tested g j b (V b)).comp
      (show Measurable (fun t : History I => t 0) from measurable_pi_apply 0)
  simp_rw [arrival_sum g T q a _ _ (hm _),Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  exact Finset.sum_congr rfl fun b hb => split_price g q a b (ht b hb) (W b) (V b) P (h b hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
