module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Chain

/-! An inequality between two measures for one step gives a bound of the expected
number of visits. The second measure does not grow under one step, and what it
loses pays for the first measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Z : Type*} [MeasurableSpace Z] {Q : Kernel Z Z} {F : Z → ℝ≥0∞} {m e : Measure Z}
  {c : ℝ≥0∞}

theorem measurable_plus {X : Type*} [MeasurableSpace X] {f g : X → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun w => f w + g w := hf.add hg

/-- The expected sum over the first n times. -/
def partialSum (Q : Kernel Z Z) (F : Z → ℝ≥0∞) (n : ℕ) (z : Z) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range n, act (iter Q k) F z

theorem measurable_partialSum (hF : Measurable F) (n : ℕ) : Measurable (partialSum Q F n) :=
  Finset.measurable_fun_sum _ fun _ _ => measurable_act _ hF

theorem partialSum_succ (hF : Measurable F) (n : ℕ) (z : Z) :
    partialSum Q F (n + 1) z = F z + act Q (partialSum Q F n) z := by
  have h : act Q (partialSum Q F n) z = ∑ k ∈ Finset.range n, act (iter Q (k + 1)) F z := by
    simp only [act_iter_succ Q _ hF]
    exact lintegral_finsetSum _ fun k _ => measurable_act _ hF
  rw [h, partialSum, Finset.sum_range_succ', act_iter_zero Q hF, add_comm]

theorem partialSum_le_succ (Q : Kernel Z Z) (F : Z → ℝ≥0∞) (n : ℕ) (z : Z) :
    partialSum Q F n z ≤ partialSum Q F (n + 1) z :=
  Finset.sum_le_sum_of_subset (Finset.range_mono n.le_succ)

theorem act_green_iSup (Q : Kernel Z Z) (F : Z → ℝ≥0∞) (z : Z) :
    act (green Q) F z = ⨆ n, partialSum Q F n z := by
  rw [act_green, ENNReal.tsum_eq_iSup_nat]
  rfl

/-- The sum over the steps of an inequality for one step. -/
theorem green_dual (h : ∀ G : Z → ℝ≥0∞, Measurable G →
      c * ∫⁻ z, act Q G z ∂m + ∫⁻ z, act Q G z ∂e ≤ ∫⁻ z, G z ∂e) (hF : Measurable F) :
    c * ∫⁻ z, act (green Q) F z ∂m ≤ c * ∫⁻ z, F z ∂m + ∫⁻ z, F z ∂e := by
  by_cases hfin : ∫⁻ z, F z ∂e = ∞
  · rw [hfin, add_top]
    exact le_top
  have hG (n : ℕ) := measurable_partialSum (Q := Q) hF n
  have hsucc (κ : Measure Z) (n : ℕ) : ∫⁻ z, partialSum Q F (n + 1) z ∂κ =
      ∫⁻ z, F z ∂κ + ∫⁻ z, act Q (partialSum Q F n) z ∂κ := by
    rw [← lintegral_add_left hF]
    exact lintegral_congr fun z => partialSum_succ hF n z
  have hstep (n : ℕ) : ∫⁻ z, act Q (partialSum Q F n) z ∂e ≤ ∫⁻ z, partialSum Q F n z ∂e :=
    le_add_self.trans (h _ (hG n))
  have hle (n : ℕ) : ∫⁻ z, partialSum Q F n z ∂e ≤ n * ∫⁻ z, F z ∂e := by
    induction n with
    | zero => simp [partialSum]
    | succ n ih =>
      rw [hsucc, Nat.cast_succ, add_mul, one_mul, add_comm]
      gcongr
      exact (hstep n).trans ih
  have hpay (n : ℕ) : c * ∫⁻ z, act Q (partialSum Q F n) z ∂m ≤ ∫⁻ z, F z ∂e := by
    have h1 : ∫⁻ z, act Q (partialSum Q F n) z ∂e ≠ ∞ := ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hfin) ((hstep n).trans (hle n))
    refine (ENNReal.add_le_add_iff_right h1).mp ((h _ (hG n)).trans ?_)
    rw [← hsucc]
    exact lintegral_mono (partialSum_le_succ Q F n)
  have hsup : ∫⁻ z, act (green Q) F z ∂m = ⨆ n, ∫⁻ z, partialSum Q F n z ∂m := by
    simp only [act_green_iSup]
    exact lintegral_iSup hG (monotone_nat_of_le_succ fun n z => partialSum_le_succ Q F n z)
  rw [hsup, ENNReal.mul_iSup]
  refine iSup_le fun n => ?_
  cases n with
  | zero => simp [partialSum]
  | succ n =>
    rw [hsucc, mul_add]
    gcongr
    exact hpay n

/-- Two functions which are ordered on a set which the paths do not leave have
ordered expected sums. -/
theorem green_mono_on {S : Set Z} {G : Z → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (hQ : ∀ z ∈ S, ∀ H K : Z → ℝ≥0∞, Measurable H → Measurable K → (∀ w ∈ S, H w ≤ K w) →
      act Q H z ≤ act Q K z) (h : ∀ w ∈ S, F w ≤ G w) {z : Z} (hz : z ∈ S) :
    act (green Q) F z ≤ act (green Q) G z := by
  have hn (n : ℕ) : ∀ z ∈ S, act (iter Q n) F z ≤ act (iter Q n) G z := by
    induction n with
    | zero =>
      intro z hz
      rw [act_iter_zero Q hF, act_iter_zero Q hG]
      exact h z hz
    | succ n ih =>
      intro z hz
      rw [act_iter_succ Q n hF, act_iter_succ Q n hG]
      exact hQ z hz _ _ (measurable_act _ hF) (measurable_act _ hG) ih
  rw [act_green, act_green]
  exact tsum_le_tsum fun n => hn n z hz

/-- A function which is dominated by one step and a source is dominated by the
expected sum of the source and by a later value. -/
theorem le_partialSum_add {S : Set Z} {G : Z → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (hQ : ∀ z ∈ S, ∀ H K : Z → ℝ≥0∞, Measurable H → Measurable K → (∀ w ∈ S, H w ≤ K w) →
      act Q H z ≤ act Q K z) (h : ∀ z ∈ S, G z ≤ F z + act Q G z) (n : ℕ) :
    ∀ z ∈ S, G z ≤ partialSum Q F n z + act (iter Q n) G z := by
  induction n with
  | zero =>
    intro z _
    rw [partialSum, Finset.sum_range_zero, zero_add, act_iter_zero Q hG]
  | succ n ih =>
    intro z hz
    refine (h z hz).trans ?_
    rw [partialSum_succ hF, act_iter_succ Q n hG, add_assoc]
    gcongr
    rw [← act_add Q (measurable_partialSum hF n)]
    exact hQ z hz _ _ hG ((measurable_partialSum hF n).add (measurable_act _ hG)) ih

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
