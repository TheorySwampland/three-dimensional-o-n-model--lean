module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Weak

/-!
# Weak limits of threshold cells with an unbounded weight

A cell is fixed by finitely many thresholds of continuous readings, and
no threshold is an atom of the limiting law. The weight is continuous
with a uniform second moment. Its integrals over each cell converge.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Filter MeasureTheory
open StatisticalMechanics.Stiffness.Orbit (integrable_of_sq tendsto_integral_of_sq
  integral_sq_le_of_tendsto)
open scoped Topology BoundedContinuousFunction

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X} {j : ℕ} {t : Fin j → X → ℝ}
    {c : Fin j → ℝ} {q : X → ℝ} {B : ℝ}

/-- The list of threshold bits. -/
def record (t : Fin j → X → ℝ) (c : Fin j → ℝ) (x : X) : Fin j → Bool :=
  fun i => decide (t i x < c i)

def ramp (δ s : ℝ) : ℝ := min 1 (max 0 (s / δ))

def tent (δ s : ℝ) : ℝ := max 0 (1 - |s| / δ)

def sharp (s : ℝ) (b : Bool) : ℝ := if decide (0 < s) = b then 1 else 0

def soft (δ s : ℝ) (b : Bool) : ℝ := if b then ramp δ s else 1 - ramp δ s

private theorem sharp_soft {δ : ℝ} (hδ : 0 < δ) (s : ℝ) (b : Bool) :
    |sharp s b - soft δ s b| ≤ tent δ s := by
  have hr₀ : 0 ≤ ramp δ s := le_min zero_le_one (le_max_left _ _)
  have h : |(if 0 < s then (1 : ℝ) else 0) - ramp δ s| ≤ tent δ s := by
    split
    case isTrue hs =>
      have hp : 0 < s / δ := div_pos hs hδ
      rw [ramp, max_eq_right hp.le, tent, abs_of_pos hs]
      rcases le_total 1 (s / δ) with h₁ | h₁
      · rw [min_eq_left h₁, sub_self, abs_zero]
        exact le_max_left _ _
      · rw [min_eq_right h₁, abs_of_nonneg (sub_nonneg.mpr h₁)]
        exact le_max_right _ _
    case isFalse hs =>
      have hp : s / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hs) hδ.le
      rw [ramp, max_eq_left hp, min_eq_right zero_le_one, sub_self, abs_zero]
      exact le_max_left _ _
  cases b
  · have he : sharp s false - soft δ s false =
        -((if 0 < s then (1 : ℝ) else 0) - ramp δ s) := by
      by_cases hs : 0 < s <;> simp [sharp, soft, hs]
    rw [he, abs_neg]
    exact h
  · have he : sharp s true - soft δ s true = (if 0 < s then (1 : ℝ) else 0) - ramp δ s := by
      by_cases hs : 0 < s <;> simp [sharp, soft, hs]
    rw [he]
    exact h

private theorem sharp_unit (s : ℝ) (b : Bool) : 0 ≤ sharp s b ∧ sharp s b ≤ 1 := by
  unfold sharp
  split <;> norm_num

private theorem soft_unit (δ s : ℝ) (b : Bool) : 0 ≤ soft δ s b ∧ soft δ s b ≤ 1 := by
  have h₀ : 0 ≤ ramp δ s := le_min zero_le_one (le_max_left _ _)
  have h₁ : ramp δ s ≤ 1 := min_le_left _ _
  cases b
  · simp only [soft, Bool.false_eq_true, ite_false]
    exact ⟨by linarith, by linarith⟩
  · simp only [soft, ite_true]
    exact ⟨h₀, h₁⟩

private theorem prod_error {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hq : |∏ k ∈ s, a k| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun k _ => (ha k).1)]
      exact Finset.prod_le_one₀ (fun k _ => (ha k).1) fun k _ => (ha k).2
    have he : a i * ∏ k ∈ s, a k - b i * ∏ k ∈ s, b k =
        (a i - b i) * ∏ k ∈ s, a k + b i * (∏ k ∈ s, a k - ∏ k ∈ s, b k) := by ring
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hq
    · rw [abs_mul, abs_of_nonneg (hb i).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb i).2).trans ih

def cellSharp (t : Fin j → X → ℝ) (c : Fin j → ℝ) (s : Fin j → Bool) (x : X) : ℝ :=
  ∏ i, sharp (c i - t i x) (s i)

def cellSoft (δ : ℝ) (t : Fin j → X → ℝ) (c : Fin j → ℝ) (s : Fin j → Bool) (x : X) : ℝ :=
  ∏ i, soft δ (c i - t i x) (s i)

def rim (δ : ℝ) (t : Fin j → X → ℝ) (c : Fin j → ℝ) (x : X) : ℝ :=
  ∑ i, tent δ (c i - t i x)

omit [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem cellSharp_eq (t : Fin j → X → ℝ) (c : Fin j → ℝ) (s : Fin j → Bool) (x : X) :
    cellSharp t c s x = if record t c x = s then 1 else 0 := by
  unfold cellSharp sharp record
  by_cases h : (fun i => decide (t i x < c i)) = s
  · rw [ite_eq_left h]
    refine Finset.prod_eq_one fun i _ => ite_eq_left ?_
    rw [← congrFun h i]
    simp only [sub_pos]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right ?_)
    simpa only [sub_pos] using hi

omit [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem cell_error {δ : ℝ} (hδ : 0 < δ) (s : Fin j → Bool) (x : X) :
    |cellSharp t c s x - cellSoft δ t c s x| ≤ rim δ t c x :=
  (prod_error _ (fun _ => sharp_unit _ _) fun _ => soft_unit _ _ _).trans
    (Finset.sum_le_sum fun _ _ => sharp_soft hδ _ _)

omit [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem cell_unit (δ : ℝ) (s : Fin j → Bool) (x : X) :
    0 ≤ cellSoft δ t c s x ∧ cellSoft δ t c s x ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => (soft_unit _ _ _).1,
    Finset.prod_le_one₀ (fun _ _ => (soft_unit _ _ _).1) fun _ _ => (soft_unit _ _ _).2⟩

omit [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem rim_bound {δ : ℝ} (hδ : 0 < δ) (x : X) :
    0 ≤ rim δ t c x ∧ rim δ t c x ≤ j := by
  refine ⟨Finset.sum_nonneg fun _ _ => le_max_left _ _, ?_⟩
  refine (Finset.sum_le_sum fun i _ => (max_le zero_le_one (sub_le_self _ (by positivity)) :
    tent δ (c i - t i x) ≤ 1)).trans_eq (by simp)

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem rim_continuous (ht : ∀ i, Continuous (t i)) (δ : ℝ) :
    Continuous (rim δ t c) := by
  unfold rim tent
  fun_prop

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem cellSoft_continuous (ht : ∀ i, Continuous (t i)) (δ : ℝ) (s : Fin j → Bool) :
    Continuous (cellSoft δ t c s) := by
  refine continuous_finsetProd _ fun i _ => ?_
  have hr : Continuous fun x => ramp δ (c i - t i x) := by
    unfold ramp
    fun_prop
  cases hs : s i
  · have he : (fun x => soft δ (c i - t i x) false) = fun x => 1 - ramp δ (c i - t i x) := by
      funext x
      simp [soft]
    rw [he]
    exact continuous_const.sub hr
  · simpa only [soft, ite_true] using hr

theorem cellSharp_measurable (ht : ∀ i, Continuous (t i)) (s : Fin j → Bool) :
    Measurable (cellSharp t c s) := by
  refine Finset.measurable_fun_prod _ fun i _ => ?_
  have hm : MeasurableSet {x | t i x < c i} := measurableSet_lt (ht i).measurable measurable_const
  cases hs : s i
  · have he : (fun x => sharp (c i - t i x) false) = fun x => if t i x < c i then 0 else 1 := by
      funext x
      by_cases h : t i x < c i <;> simp [sharp, h]
    rw [he]
    exact Measurable.ite hm measurable_const measurable_const
  · have he : (fun x => sharp (c i - t i x) true) = fun x => if t i x < c i then 1 else 0 := by
      funext x
      by_cases h : t i x < c i <;> simp [sharp, h]
    rw [he]
    exact Measurable.ite hm measurable_const measurable_const

/-- The rim of the thresholds has small mass in the limiting law. -/
theorem rim_limit (ht : ∀ i, Continuous (t i))
    (hc : ∀ i, Q.toMeasure {x | t i x = c i} = 0) :
    Tendsto (fun n : ℕ => ∫ x, rim (1 / ((n : ℝ) + 1)) t c x ∂Q.toMeasure) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := Q.toMeasure)
    (F := fun n : ℕ => rim (1 / ((n : ℝ) + 1)) t c) (f := fun _ => 0) (fun _ => (j : ℝ))
    (fun n => (rim_continuous ht _).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall fun x => by
      have hb := rim_bound (t := t) (c := c) (δ := 1 / ((n : ℝ) + 1)) (by positivity) x
      rw [Real.norm_of_nonneg hb.1]
      exact hb.2) ?_
  · simpa using h
  have hae : ∀ᵐ x ∂Q.toMeasure, ∀ i, t i x ≠ c i :=
    ae_all_iff.mpr fun i => by simpa [ae_iff] using hc i
  filter_upwards [hae] with x hx
  have hz (i : Fin j) : Tendsto (fun n : ℕ => tent (1 / ((n : ℝ) + 1)) (c i - t i x)) atTop (𝓝 0) := by
    have hp : 0 < |c i - t i x| := abs_pos.mpr (sub_ne_zero.mpr (hx i).symm)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / |c i - t i x|)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    symm
    refine max_eq_left (sub_nonpos.mpr ?_)
    rw [div_div_eq_mul_div, div_one]
    have h₁ := (div_lt_iff₀ hp).mp (hN.trans_le hn')
    nlinarith
  simpa only [rim, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun i _ => hz i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
