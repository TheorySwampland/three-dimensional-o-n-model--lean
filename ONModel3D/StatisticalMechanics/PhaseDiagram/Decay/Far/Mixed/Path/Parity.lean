module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near.Remainder.Monotone

/-! Alternating cuts in the presence of an arbitrary table of other legs, as in
arrival/mixed.md (3). The first chain stops either at a leg of opposite sign after
an even number of cuts or at a leg of equal sign after an odd number. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Path

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Duration.Cut
open MvPolynomial (X C pderiv)
open Remainder (twins ways)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)
  {q : I → ℝ}

/-- The contribution between two sites with `e` the parity of the number of cuts.
The polynomial `R` is read in the remaining graph. -/
def strand (a : I → ℝ≥0) (R : Duration.Cut.Poly I) (v w : I) (n e : ℕ) : Reading I := fun q =>
  ∑ k ∈ Finset.range (n + 1), ways e n k *
    cuts g a (Pi.single w 1) (value g (R * twins a ^ (n - k))) k (Pi.single v 1) q

theorem measurable_strand (a : I → ℝ≥0) (R : Duration.Cut.Poly I) (v w : I) (n e : ℕ) :
    Measurable (strand g a R v w n e) :=
  Finset.measurable_fun_sum _ fun _ _ =>
    (measurable_cuts g a _ (measurable_value g _) _ _).const_mul _

theorem strand_zero (a : I → ℝ≥0) (R : Duration.Cut.Poly I) (v w : I) (e : ℕ) (q : I → ℝ) :
    strand g a R v w 0 e q = if e = 0 then act (bare g v w) (value g R) q else 0 := by
  rw [strand, Finset.sum_range_one, ways, cuts, single_pair]
  simp [eq_comm]

theorem strand_step (a : I → ℝ≥0) (R : Duration.Cut.Poly I) (v w : I) (n : ℕ) {e : ℕ}
    (he : e < 2) (q : I → ℝ) :
    strand g a R v w (n + 1) e q =
      (if e = 0 then act (bare g v w) (value g (R * twins a ^ (n + 1))) q else 0) +
        ∑ b, act (bare g v b) (fun s =>
          ((2 * (n + 1) : ℕ) : ℝ≥0∞) * a b * strand g a R b w n (1 - e) s) q := by
  have hm (k : ℕ) (b : I) : Measurable
      (cuts g a (Pi.single w 1) (value g (R * twins a ^ (n - k))) k (Pi.single b 1)) :=
    measurable_cuts g a _ (measurable_value g _) _ _
  have h1 (b : I) : act (bare g v b)
      (fun s => ((2 * (n + 1) : ℕ) : ℝ≥0∞) * a b * strand g a R b w n (1 - e) s) q =
      ∑ k ∈ Finset.range (n + 1), ((2 * (n + 1) : ℕ) : ℝ≥0∞) * ways (1 - e) n k * (a b *
        act (mix g (Pi.single b 1) (Pi.single v 1))
          (cuts g a (Pi.single w 1) (value g (R * twins a ^ (n - k))) k (Pi.single b 1)) q) := by
    rw [act_scale _ (measurable_strand g a R b w n (1 - e))]
    unfold strand
    rw [Marks.act_sum _ _ fun k _ => (hm k b).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [act_scale _ (hm k b), Site.mix_flip g _ _ (hm k b), single_pair]
    ring
  rw [strand, Finset.sum_range_succ', add_comm]
  simp only [h1, Nat.add_sub_add_right]
  rw [Finset.sum_comm (s := Finset.univ)]
  congr 1
  · rw [ways, cuts, single_pair]
    simp [eq_comm]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, Remainder.ways_succ (e := 1 - e) (e' := e) (by omega) (by omega)]
    rfl

/-- The letter at the start of the chain, positive for zero and negative for one. -/
def side (e : ℕ) (x : I) : I ⊕ I := if e = 0 then Sum.inl x else Sum.inr x

theorem start (hq : 0 ≤ q) {e : ℕ} (he : e < 2) (v : I) (R : Duration.Cut.Poly I) :
    value g (X (side e v) * R) q =
      ∑ b, act (bare g v b) (value g (pderiv (side (1 - e) b) R)) q := by
  rcases show e = 0 ∨ e = 1 by omega with rfl | rfl
  · exact pull g hq v R
  · exact Remainder.pull_negative g hq v R

omit [DecidableEq I] in
theorem side_deriv (a : I → ℝ≥0) (x : I) (e : ℕ) :
    pderiv (side e x) (twins a) = C (2 * a x) * X (side e x) := by
  unfold side
  split_ifs
  exacts [Remainder.pderiv_positive a x, Remainder.pderiv_negative a x]

/-- The endpoint is selected by differentiating the remaining table. -/
theorem split_strand (a : I → ℝ≥0) (R : Duration.Cut.Poly I) (n : ℕ) {e : ℕ} (he : e < 2)
    (v : I) (hq : 0 ≤ q) :
    value g (X (side e v) * (R * twins a ^ n)) q =
      ∑ w, (strand g a (pderiv (side (1 - e) w) R) v w n 0 q +
        strand g a (pderiv (side e w) R) v w n 1 q) := by
  induction n generalizing e v q with
  | zero =>
    simp only [pow_zero, mul_one, strand_zero,
      ite_eq_right (show (1 : ℕ) ≠ 0 by decide), add_zero]
    exact start g hq he v R
  | succ n ih =>
    let K (b : I) : ℝ≥0∞ := ((2 * (n + 1) : ℕ) : ℝ≥0∞) * a b
    let L (b w : I) := strand g a (pderiv (side (1 - e) w) R) b w n 1
    let H (b w : I) := strand g a (pderiv (side e w) R) b w n 0
    have hmL (b w : I) : Measurable (L b w) := measurable_strand g _ _ _ _ _ _
    have hmH (b w : I) : Measurable (H b w) := measurable_strand g _ _ _ _ _ _
    have step (b : I) :
        act (bare g v b) (value g (pderiv (side (1 - e) b) (R * twins a ^ (n + 1)))) q =
          act (bare g v b) (value g (pderiv (side (1 - e) b) R * twins a ^ (n + 1))) q +
          ∑ w, (act (bare g v b) (fun s => K b * L b w s) q +
            act (bare g v b) (fun s => K b * H b w s) q) := by
      rw [Remainder.pderiv_power a (side_deriv a b _) rfl n, map_add, Pi.add_def,
        act_add _ (measurable_value g _)]
      congr 1
      have h1 := Marks.act_sum (bare g v b) Finset.univ (q := q)
        (f := fun w s => K b * L b w s + K b * H b w s) fun w _ =>
          ((hmL b w).const_mul _).add ((hmH b w).const_mul _)
      simp only [act_add _ ((hmL b _).const_mul _)] at h1
      refine Eq.trans ?_ h1
      refine Marks.congr _ hq fun s hs _ => ?_
      rw [value_C, ih (show 1 - e < 2 by omega) b hs, show 1 - (1 - e) = e by omega]
      have hK : ((((n + 1 : ℕ) : ℝ≥0) * (2 * a b) : ℝ≥0) : ℝ≥0∞) = K b := by
        simp only [K]; push_cast; ring
      rw [hK, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by rw [mul_add, add_comm]
    rw [start g hq he, Finset.sum_congr rfl fun b _ => step b, Finset.sum_add_distrib,
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [strand_step g _ _ _ _ _ (by norm_num : 0 < 2), strand_step g _ _ _ _ _ (by norm_num : 1 < 2),
      ite_eq_left rfl, ite_eq_right (show (1 : ℕ) ≠ 0 by decide), zero_add, Finset.sum_add_distrib,
      add_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Path
end
