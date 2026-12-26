module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Setup
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Walk.Total
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Visit

/-! Before the first visit to the marked site its squared radius stays
one. The pair source therefore propagates without a terminal term until
the visit, when it pays for every ordinary continuation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor

open NonGaussian NonGaussian.Bridge MeasureTheory
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)

private def truncated (T : Walk.Reading I) (x : I) (n : ℕ) (a : I) (h : History I) : ℝ≥0∞ :=
  ∑' w : List I, if w.length < n ∧ x ∈ a :: w then run g a w (T (finish a w)) h else 0

private theorem truncated_step {T : Walk.Reading I} (ht : ∀ j, Measurable (T j))
    (x : I) (n : ℕ) (a : I) (h : History I) (ha : a ≠ x) :
    truncated g T x (n+1) a h = Walk.step g (truncated g T x n) a h := by
  have hm (w : List I) : x ∈ a :: w ↔ x ∈ w := by simp [ha.symm]
  rw [truncated, tsum_list]
  simp only [hm, List.not_mem_nil, and_false, ite_false, zero_add, List.length_cons,
    Nat.succ_lt_succ_iff, run_cons, finish_cons, Walk.step]
  refine Finset.sum_congr rfl fun j _ => ?_
  let f (w : List I) := if w.length < n ∧ x ∈ j :: w then run g j w (T (finish j w)) else 0
  have hf (w : List I) : Measurable (f w) := by
    unfold f
    split
    · exact measurable_run _ _ _ (ht _)
    · exact measurable_const
  have he : truncated g T x n j = fun u => ∑' w, f w u := by
    funext u
    simp only [truncated, f, ite_apply, Pi.zero_apply]
  rw [he, hold_tsum _ hf, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun w => by
    unfold f
    split
    · rfl
    · simp [hold]

private theorem truncated_le (b x : I) (n : ℕ) (a : I) (h : History I)
    (hh : 0 ≤ h 0) (hx : h 0 x = 1) :
    truncated g (Walk.last (Walk.stop b (vacuum g))) x n a h ≤
      ENNReal.ofReal (pairSource g (h 0) a b x) := by
  induction n generalizing a h with
  | zero => simp [truncated]
  | succ n ih =>
    by_cases ha : a = x
    · subst a
      rw [pairSource_at_start, hx, one_mul, ← Walk.stop_source g hh]
      unfold truncated Walk.integral Walk.series
      refine tsum_le_tsum fun w => ?_
      split
      · exact le_rfl
      · exact zero_le
    rw [truncated_step g (Walk.measurable_last
      (Walk.stop_continuous b (continuous_vacuum g))) x n a h ha]
    let F (j : I) (q : I → ℝ) := pairSource g q j b x
    refine le_trans (b := Walk.step g (Walk.lift F) a h) ?_ ?_
    · exact Finset.sum_le_sum fun j _ => mul_le_mul_right (hold_mono a h fun t ht =>
        ih j _ (record_nonneg hh ht.1.le)
          (by rw [record_zero, Function.update_of_ne (Ne.symm ha), hx])) _
    rw [Walk.step_real g (F := F) (fun j => continuous_pairSource g j b x) a h hh
        (fun j q hq _ => pairSource_nonneg g hq j b x), pairSource_before_visit g hh a b x ha]

private theorem series_le (a b x : I) :
    (∑' w : List I, if x ∈ a :: w then
      run g a w (Walk.last (Walk.stop b (vacuum g)) (finish a w)) (initial 1) else 0) ≤
      ENNReal.ofReal (pairSource g 1 a b x) := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let n := s.sup List.length + 1
  refine le_trans ?_ (truncated_le g b x n a (initial 1) zero_le_one rfl)
  refine le_trans ?_ (sum_le_tsum (f := fun w : List I =>
    if w.length < n ∧ x ∈ a :: w then
      run g a w (Walk.last (Walk.stop b (vacuum g)) (finish a w)) (initial 1) else 0) s)
  exact Finset.sum_le_sum fun w hw => by
    have hw' : w.length < n := Nat.lt_succ_of_le (Finset.le_sup hw)
    simp only [hw', true_and, le_refl]

theorem hit_le (a b x : I) : hit g a b x ≤ ENNReal.ofReal (pairResponse g 1 a b x) := by
  rw [hit, tsum_list, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [ite_eq_right List.not_mem_nil, zero_add, pairResponse,
      ENNReal.ofReal_div_of_pos (vacuum_pos g 1), div_eq_mul_inv]
    refine le_trans ?_ (mul_le_mul_left (series_le g a b x) _)
    rw [← ENNReal.tsum_mul_right]
    refine le_of_eq (tsum_congr fun w => ?_)
    rw [Walk.run_stop]
    by_cases he : finish a w = b <;> by_cases hm : x ∈ a :: w <;>
      simp only [ordinary, he, hm, and_self, true_and, ite_true, ite_false, zero_mul,
        div_eq_mul_inv, terminal]
  · intro j _ hj
    simp [ordinary,hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor
end
