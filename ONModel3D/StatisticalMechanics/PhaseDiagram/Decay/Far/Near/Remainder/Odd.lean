module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near.Remainder.Flip

/-! Two positive labels against powers of the double labels of both signs. The chain
which starts at the first label passes an odd number of double labels and ends at the
second one, tensor/cut.md and arrival/remote.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Remainder

open MeasureTheory MvPolynomial
open scoped ENNReal NNReal
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Duration.Cut

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)
  {q : I → ℝ}

/-- The number of ways to pass `k` of `n` double labels of parity `e`, two at a time. -/
def ways (e n k : ℕ) : ℝ≥0∞ := if k % 2 = e then ((2 ^ k * n.descFactorial k : ℕ) : ℝ≥0∞) else 0

/-- The chains from `v` to `w` with a number of cuts of parity `e`. -/
def part (a : I → ℝ≥0) (w : I) (e n : ℕ) (v : I) : Reading I := fun q =>
  ∑ k ∈ Finset.range (n + 1),
    ways e n k * cuts g a (Pi.single w 1) (value g (twins a ^ (n - k))) k (Pi.single v 1) q

theorem measurable_part (a : I → ℝ≥0) (w : I) (e n : ℕ) (v : I) :
    Measurable (part g a w e n v) :=
  Finset.measurable_fun_sum _ fun _ _ =>
    (measurable_cuts g a _ (measurable_value g _) _ _).const_mul _

theorem ways_succ {e e' : ℕ} (he : e < 2) (he' : e' = 1 - e) (n k : ℕ) :
    ways e' (n + 1) (k + 1) = ((2 * (n + 1) : ℕ) : ℝ≥0∞) * ways e n k := by
  unfold ways
  have hp : (k + 1) % 2 = e' ↔ k % 2 = e := by omega
  by_cases h : k % 2 = e
  · rw [ite_eq_left h, ite_eq_left (hp.mpr h), ← Nat.cast_mul]
    congr 1
    rw [Nat.succ_descFactorial_succ, pow_succ]
    ring
  · rw [ite_eq_right h, ite_eq_right (fun hh => h (hp.mp hh)), mul_zero]

/-- One more chain in front. -/
theorem sum_part (a : I → ℝ≥0) (w : I) {e e' : ℕ} (he : e < 2) (he' : e' = 1 - e) (n : ℕ) (v : I)
    (q : I → ℝ) :
    ∑ b, act (bare g v b) (fun s => ((2 * (n + 1) : ℕ) : ℝ≥0∞) * a b * part g a w e n b s) q =
      ∑ k ∈ Finset.range (n + 1), ways e' (n + 1) (k + 1) *
        cuts g a (Pi.single w 1) (value g (twins a ^ (n - k))) (k + 1) (Pi.single v 1) q := by
  have hm (k : ℕ) (b : I) : Measurable
      (cuts g a (Pi.single w 1) (value g (twins a ^ (n - k))) k (Pi.single b 1)) :=
    measurable_cuts g a _ (measurable_value g _) _ _
  have h1 (b : I) : act (bare g v b)
      (fun s => ((2 * (n + 1) : ℕ) : ℝ≥0∞) * a b * part g a w e n b s) q =
      ∑ k ∈ Finset.range (n + 1), ((2 * (n + 1) : ℕ) : ℝ≥0∞) * ways e n k * (a b *
        act (mix g (Pi.single b 1) (Pi.single v 1))
          (cuts g a (Pi.single w 1) (value g (twins a ^ (n - k))) k (Pi.single b 1)) q) := by
    rw [act_scale _ (measurable_part g a w e n b)]
    unfold part
    rw [Marks.act_sum _ _ fun k _ => (hm k b).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [act_scale _ (hm k b), Site.mix_flip g _ _ (hm k b), single_pair]
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, ways_succ he he']
  rfl

omit [DecidableEq I] in
theorem pderiv_power (a : I → ℝ≥0) {l : I ⊕ I} {c : ℝ≥0} {R T : Duration.Cut.Poly I}
    (hT : pderiv l (twins a) = C c * X l) (hR : pderiv l R = T) (n : ℕ) :
    pderiv l (R * twins a ^ (n + 1)) =
      T * twins a ^ (n + 1) + C ((n + 1 : ℕ) * c) * (X l * (R * twins a ^ n)) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, hT, hR, Nat.add_sub_cancel]
  simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
  ring

/-- The tables of the two positive labels, and of a negative and a positive label. -/
theorem table_parts (a : I → ℝ≥0) (w : I) (n : ℕ) : ∀ (v : I) (q : I → ℝ), 0 ≤ q →
    value g (X (Sum.inl v) * (X (Sum.inl w) * twins a ^ n)) q = part g a w 1 n v q ∧
      value g (X (Sum.inr v) * (X (Sum.inl w) * twins a ^ n)) q = part g a w 0 n v q := by
  have hend (n : ℕ) (v : I) (q : I → ℝ) :
      ∑ c, act (bare g v c) (value g (pderiv (Sum.inl c) (X (Sum.inl w)) * twins a ^ n)) q =
        cuts g a (Pi.single w 1) (value g (twins a ^ n)) 0 (Pi.single v 1) q := by
    rw [cuts, single_pair, Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
    · rw [pderiv_X_self, one_mul]
    · intro c _ hc
      rw [pderiv_X_of_ne (by simpa using hc.symm), zero_mul, map_zero]
      exact Marks.act_zero _ q
  induction n with
  | zero =>
    intro v q hq
    constructor
    · rw [pull g hq, part, Finset.sum_range_one, ways, ite_eq_right (by norm_num), zero_mul]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [pow_zero, mul_one, pderiv_X_of_ne (by simp), map_zero]
      exact Marks.act_zero _ q
    · rw [pull_negative g hq, part, Finset.sum_range_one, ways, ite_eq_left (by norm_num)]
      have := hend 0 v q
      simp only [pow_zero, mul_one] at this ⊢
      rw [this]
      simp
  | succ n ih =>
    have hs (x : I) (e : ℕ) (l : I ⊕ I) (hl : ∀ s, 0 ≤ s →
        value g (X l * (X (Sum.inl w) * twins a ^ n)) s = part g a w e n x s) (c : I) (v : I)
        (q : I → ℝ) (hq : 0 ≤ q) :
        act (bare g v c) (value g (C ((n + 1 : ℕ) * (2 * a x)) *
          (X l * (X (Sum.inl w) * twins a ^ n)))) q =
        act (bare g v c) (fun s => ((2 * (n + 1) : ℕ) : ℝ≥0∞) * a x * part g a w e n x s) q := by
      refine Marks.congr _ hq fun s h _ => ?_
      rw [value_C, hl s h]
      push_cast
      ring
    intro v q hq
    constructor
    · rw [pull g hq, part, Finset.sum_range_succ', ways, ite_eq_right (by norm_num), zero_mul,
        add_zero]
      simp only [Nat.add_sub_add_right]
      rw [← sum_part g a w (e := 0) (e' := 1) (by norm_num) (by norm_num) n v q]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [pderiv_power a (pderiv_negative a b) (pderiv_X_of_ne (by simp)) n, zero_mul, zero_add]
      exact hs b 0 _ (fun s h => (ih b s h).2) b v q hq
    · rw [pull_negative g hq, part, Finset.sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero]
      rw [← sum_part g a w (e := 1) (e' := 0) (by norm_num) (by norm_num) n v q, ← hend,
        ways, ite_eq_left (by norm_num)]
      refine Eq.trans ?_ (add_comm _ _)
      simp only [pow_zero, Nat.descFactorial_zero, mul_one, Nat.cast_one, one_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [pderiv_power a (pderiv_positive a b) rfl n, map_add]
      have hadd := act_add (bare g v b) (measurable_value g
        (pderiv (Sum.inl b) (X (Sum.inl w)) * twins a ^ (n + 1)))
        (value g (C ((n + 1 : ℕ) * (2 * a b)) * (X (Sum.inl b) * (X (Sum.inl w) * twins a ^ n)))) q
      refine hadd.trans (congrArg _ ?_)
      exact hs b 1 _ (fun s h => (ih b s h).1) b v q hq

/-- Two positive labels against a power of the double labels, by the time of one chain. -/
theorem table_odd (a : I → ℝ≥0) (v w : I) (n : ℕ) (hq : 0 ≤ q) :
    value g (X (Sum.inl v) * (X (Sum.inl w) * twins a ^ n)) q =
      act (bare g v w) (fun s => ∑ k ∈ Finset.range (n + 1),
        (if k % 2 = 1 then ((2 ^ k * n.choose k : ℕ) : ℝ≥0∞) else 0) *
          (elapsed a q s ^ k * value g (twins a ^ (n - k)) s)) q := by
  have hm (k : ℕ) : Measurable fun s => elapsed a q s ^ k * value g (twins a ^ (n - k)) s :=
    ((measurable_elapsed a q).pow_const k).mul (measurable_value g _)
  rw [(table_parts g a w n v q hq).1, part, Marks.act_sum _ _ fun k _ => (hm k).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [act_scale _ (hm k)]
  have h := cuts_power g a (Pi.single w 1) (measurable_value g (twins a ^ (n - k))) k 0
    (Pi.single v 1) hq
  rw [Nat.factorial_zero, Nat.cast_one, one_mul, zero_add, cuts, single_pair] at h
  rw [h, ways]
  split_ifs
  · rw [← mul_assoc, ← Nat.cast_mul, Nat.descFactorial_eq_factorial_mul_choose]
    congr 2
    ring
  · rw [zero_mul, zero_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Remainder
end
