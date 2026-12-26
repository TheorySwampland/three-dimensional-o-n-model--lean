module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law.Mean

/-! A polynomial test changes little in mean square if its bounded argument is
perturbed by an error small in the first finitely many moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law

open Finset MeasureTheory Filter
open Polynomial
open scoped Classical ENNReal Topology

variable {x y M : ℝ}

/-- A Lipschitz constant on the interval of radius `M + 1`. -/
def modulus (p : ℝ[X]) (M : ℝ) : ℝ := ∑ n ∈ p.support, |p.coeff n| * n * (M + 1) ^ p.natDegree

theorem modulus_nonneg (p : ℝ[X]) (hM : 0 ≤ M) : 0 ≤ modulus p M :=
  sum_nonneg fun _ _ => by positivity

theorem diff_le (p : ℝ[X]) (hM : 0 ≤ M) {C : ℝ} (hC : 1 ≤ C)
    (h : max |x| |y| ≤ (M + 1) * C) :
    |p.eval x - p.eval y| ≤ modulus p M * (|x - y| * C ^ p.natDegree) := by
  simp only [eval_eq_sum, Polynomial.sum, modulus, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
  rw [← mul_sub, abs_mul]
  have h₁ : n - 1 ≤ p.natDegree := (Nat.sub_le _ _).trans (le_natDegree_of_mem_supp _ hn)
  have h₂ : 1 ≤ (M + 1) * C := one_le_mul_of_one_le_of_one_le (by linarith) hC
  have h₃ : max |x| |y| ^ (n - 1) ≤ ((M + 1) * C) ^ p.natDegree :=
    (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) h _).trans (pow_le_pow_right₀ h₂ h₁)
  refine (mul_le_mul_of_nonneg_left (abs_pow_sub_pow_le x y n) (abs_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ (by positivity))
    (abs_nonneg _)).trans_eq ?_
  rw [mul_pow]
  ring

theorem lipschitz (p : ℝ[X]) (hM : 0 ≤ M) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |p.eval x - p.eval y| ≤ modulus p M * |x - y| := by
  simpa using diff_le (x := x) (y := y) p hM (le_refl (1 : ℝ))
    (by rw [mul_one]; exact max_le (by linarith) (by linarith))

theorem test_sq (p : ℝ[X]) (hM : 0 ≤ M) (hy : |y| ≤ M) (x : ℝ) :
    (p.eval x - p.eval y) ^ 2 ≤ modulus p M ^ 2 * (|x - y| ^ 2 + |x - y| ^ (2 * (p.natDegree + 1))) := by
  let d := |x - y|
  have hd : 0 ≤ d := abs_nonneg _
  have h₁ : |x| ≤ d + |y| := by simpa [d] using abs_add_le (x - y) y
  have h₂ : max |x| |y| ≤ (M + 1) * max 1 d := by
    have h₃ : 1 ≤ max 1 d := le_max_left _ _
    have h₄ := le_max_right (1 : ℝ) d
    have h₅ : M ≤ M * max 1 d := le_mul_of_one_le_right hM h₃
    exact max_le (by linarith) (by linarith)
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) (diff_le p hM (le_max_left 1 d) h₂) 2
  rw [sq_abs, mul_pow] at h₃
  refine h₃.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rcases le_total d 1 with h | h
  · rw [max_eq_left h, one_pow, mul_one]
    exact le_add_of_nonneg_right (by positivity)
  · rw [max_eq_right h, Nat.mul_comm 2, pow_mul, pow_succ' _ p.natDegree]
    exact le_add_of_nonneg_left (sq_nonneg _)

variable {k J : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Measure Ω}
  {B κ ε : ℝ} {Y : Ω → Fin k → ℝ}

/-- Apply a polynomial at every level and average the results. -/
def applyAvg (P : ℝ[X]) (y : Fin k → ℝ) := avg fun i => P.eval (y i)

theorem measurable_applyAvg (P : ℝ[X]) (hY : ∀ i, Measurable fun ω => Y ω i) :
    Measurable fun ω => applyAvg P (Y ω) :=
  measurable_avg (Y := fun ω i => P.eval (Y ω i)) fun i => P.continuous.measurable.comp (hY i)

theorem moment_error (hk : 0 < k) (hY : Sample B J m Y) {s : ℕ} (hs : 1 ≤ s) (P : ℝ[X])
    (hP : ∀ μ : Measure ℝ, Weight.Growth B J μ →
      Integrable (fun t => |P.eval t - (t + κ)⁻¹| ^ s) μ ∧
        ∫ t, |P.eval t - (t + κ)⁻¹| ^ s ∂μ ≤ ε) :
    Integrable (fun ω => |applyAvg P (Y ω) - weight κ (Y ω)| ^ s) m ∧
      ∫ ω, |applyAvg P (Y ω) - weight κ (Y ω)| ^ s ∂m ≤ ε := by
  let R (ω : Ω) (i : Fin k) := |P.eval (Y ω i) - (Y ω i + κ)⁻¹| ^ s
  have h1 (i : Fin k) : Integrable (fun ω => R ω i) m ∧ ∫ ω, R ω i ∂m ≤ ε := by
    obtain ⟨hi, hb⟩ := hP _ (hY.growth i)
    rw [integral_map (hY.meas i).aemeasurable hi.aestronglyMeasurable] at hb
    exact ⟨(integrable_map_measure hi.aestronglyMeasurable (hY.meas i).aemeasurable).mp hi, hb⟩
  have h2 := integral_avg (Y := R) fun i => (h1 i).1
  have h3 (ω) : |applyAvg P (Y ω) - weight κ (Y ω)| ^ s ≤ avg (R ω) :=
    avg_pow_le hk _ _ hs
  have hi : Integrable (fun ω => |applyAvg P (Y ω) - weight κ (Y ω)| ^ s) m := by
    have ha := measurable_applyAvg P hY.meas
    have hb := measurable_weight κ hY.meas
    refine h2.1.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact h3 ω
  exact ⟨hi, (integral_mono hi h2.1 h3).trans (h2.2.le.trans (avg_le hk fun i => (h1 i).2))⟩

/-- The test of the mean weight can be replaced in mean square by a polynomial test
on the times, uniformly over all laws with the prescribed moments. -/
theorem uniform_test (p : ℝ[X]) (hκ : 0 < κ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ (P : ℝ[X]) (J : ℕ), ∀ (k : ℕ), 0 < k → ∀ (Ω : Type) [MeasurableSpace Ω] (m : Measure Ω)
        (Y : Ω → Fin k → ℝ), Sample B J m Y →
      Integrable (fun ω => (p.eval (applyAvg P (Y ω)) - p.eval (weight κ (Y ω))) ^ 2) m ∧
        ∫ ω, (p.eval (applyAvg P (Y ω)) - p.eval (weight κ (Y ω))) ^ 2 ∂m ≤ ε := by
  let L := modulus p κ⁻¹ ^ 2
  have hL : 0 ≤ L := sq_nonneg _
  let r := 2 * (p.natDegree + 1)
  let e := ε / (2 * L + 1)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨P, J, hP⟩ := Weight.exists_weight hκ hB he r
  refine ⟨P, J, fun k hk Ω _ m Y hY => ?_⟩
  have hr : 2 ≤ r := by unfold r; omega
  have h2 := moment_error hk hY (s := 2) (by decide) P fun μ h => hP μ h 2 (by decide) hr
  have h3 := moment_error hk hY (s := r) (by omega) P fun μ h => hP μ h r (by omega) le_rfl
  have h4 := (h2.1.add h3.1).const_mul L
  have h5 : ∀ᵐ ω ∂m, (p.eval (applyAvg P (Y ω)) - p.eval (weight κ (Y ω))) ^ 2 ≤
      L * (|applyAvg P (Y ω) - weight κ (Y ω)| ^ 2 + |applyAvg P (Y ω) - weight κ (Y ω)| ^ r) := by
    filter_upwards [hY.half] with ω hω
    have hw := weight_mem hk hκ hω
    exact test_sq p (by positivity) (by rw [abs_of_pos hw.1]; exact hw.2) _
  have hi : Integrable (fun ω => (p.eval (applyAvg P (Y ω)) - p.eval (weight κ (Y ω))) ^ 2) m := by
    have ha := p.continuous.measurable.comp (measurable_applyAvg P hY.meas)
    have hb := p.continuous.measurable.comp (measurable_weight κ hY.meas)
    refine h4.mono' ((ha.sub hb).pow_const 2).aestronglyMeasurable (h5.mono fun ω hω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hω
  refine ⟨hi, (integral_mono_ae hi h4 h5).trans ?_⟩
  rw [integral_const_mul, integral_add' h2.1 h3.1]
  refine (mul_le_mul_of_nonneg_left (add_le_add h2.2 h3.2) hL).trans ?_
  have h6 : e * (2 * L + 1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law
end
