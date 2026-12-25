module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Walk.Sum
public import Mathlib.Probability.Kernel.Basic

/-! The first step of a chain and the total mass of the chains without a weight,
traceaxis/active.md (4). The table left by a chain depends on the initial table
only, so the traces form a finite kernel on the tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge hiding Graph
open Walk (series step unfold_series series_le)

variable {I E : Type}

theorem Inside.update [DecidableEq I] {q : I → ℝ} (h : Inside q) (a : I) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ q a) : Inside (Function.update q a t) := by
  constructor <;> intro x <;> by_cases hx : x = a
  · subst hx; simpa using h0
  · simpa [hx] using h.1 x
  · subst hx; simpa using h1.trans (h.2 x)
  · simpa [hx] using h.2 x

theorem measurable_clip : Measurable (clip (I := I)) :=
  Measurable.of_eval fun x =>
    measurable_const.max (measurable_const.min (measurable_pi_apply x))

variable [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)

/-- The terminal reading of a function of the table left. -/
def closing (b : I) (φ : (I → ℝ) → ℝ≥0∞) (a : I) : History I → ℝ≥0∞ :=
  if a = b then hold b fun h => φ (h 0) else fun _ => 0

omit [Fintype I] in
theorem measurable_closing (b : I) {φ : (I → ℝ) → ℝ≥0∞} (hφ : Measurable φ) (a : I) :
    Measurable (closing b φ a) := by
  unfold closing
  split_ifs
  exacts [measurable_hold b (hφ.comp (measurable_pi_apply 0)), measurable_const]

omit [Fintype I] in
theorem lintegral_series (a b : I) (h : History I) {φ : (I → ℝ) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ u, φ (u 0) ∂Walk.paths g a b h = series g (closing b φ) a h := by
  rw [Walk.paths_eval g a b h (f := fun u => φ (u 0)) (hφ.comp (measurable_pi_apply 0)), series]
  refine tsum_congr fun w => ?_
  unfold closing
  split_ifs with hw
  · rfl
  · exact (run_zero g a w h).symm

omit [Fintype I] in
theorem series_present (b : I) (φ : (I → ℝ) → ℝ≥0∞) (a : I) {h k : History I} (hk : h 0 = k 0) :
    series g (closing b φ) a h = series g (closing b φ) a k := by
  refine tsum_congr fun w => run_present g a w (fun u v huv => ?_) h k hk
  unfold closing
  split_ifs
  · rw [hold, hold, huv]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t _ => by
      simp only [record_zero, huv]
  · rfl

omit [Fintype I] in
theorem lintegral_trace (a b : I) (q : I → ℝ) {φ : (I → ℝ) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ r, φ r ∂trace g a b q = series g (closing b φ) a (initial (clip q)) := by
  rw [trace, lintegral_map hφ (measurable_pi_apply 0), lintegral_series g a b _ hφ]

/-- The first stay and the first jump. -/
theorem trace_step (a b : I) {q : I → ℝ} (hq : Inside q) {φ : (I → ℝ) → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ r, φ r ∂trace g a b q =
      (if a = b then ∫⁻ t in Set.Ioo 0 (q a), φ (Function.update q a t) else 0) +
        ∑ c, ENNReal.ofReal (g.jump a c) *
          ∫⁻ t in Set.Ioo 0 (q a), ∫⁻ r, φ r ∂trace g c b (Function.update q a t) := by
  rw [lintegral_trace g a b q hφ, unfold_series g (measurable_closing b hφ), clip_eq hq]
  congr 1
  · unfold closing
    split_ifs with h
    · subst h
      rfl
    · rfl
  · unfold step
    refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
    rw [hold]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [lintegral_trace g c b _ hφ, clip_eq (hq.update a ht.1.le ht.2.le)]
    exact series_present g b φ c rfl

theorem measurable_trace (a b : I) : Measurable (trace g a b) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have he (q : I → ℝ) : trace g a b q s =
      series g (closing b (s.indicator 1)) a (initial (clip q)) := by
    rw [← lintegral_trace g a b q (measurable_one.indicator hs), lintegral_indicator_one hs]
  simp only [he]
  refine (Walk.measurable_series g (measurable_closing b (measurable_one.indicator hs)) a).comp ?_
  exact Measurable.of_eval fun _ => measurable_clip

/-- The largest total rate of a site, plus one. -/
def speed : ℝ := 1 + ∑ a, ∑ c, g.jump a c

theorem speed_pos : 1 ≤ speed g :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => g.jump_nonneg a c)

theorem row_le (a : I) : 1 + ∑ c, g.jump a c ≤ speed g :=
  add_le_add_right (Finset.single_le_sum
    (f := fun a => ∑ c, g.jump a c) (fun a _ => Finset.sum_nonneg fun c _ => g.jump_nonneg a c)
    (Finset.mem_univ a)) 1

/-- The exponential majorant of all chains. -/
def majorant (q : I → ℝ) : ℝ := Real.exp (speed g * ∑ x, q x)

theorem majorant_update (a : I) (q : I → ℝ) (t : ℝ) :
    majorant g (Function.update q a t) = majorant g q * Real.exp (speed g * (t - q a)) := by
  rw [majorant, majorant, ← Real.exp_add, Finset.sum_update_of_mem (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a), Finset.sdiff_singleton_eq_erase]
  congr 1
  ring

theorem integral_majorant (a : I) (q : I → ℝ) :
    ∫ t in (0 : ℝ)..q a, majorant g (Function.update q a t) ≤ majorant g q / speed g := by
  have hs : (0 : ℝ) < speed g := zero_lt_one.trans_le (speed_pos g)
  simp only [majorant_update, intervalIntegral.integral_const_mul]
  have he : ∫ t in (0 : ℝ)..q a, Real.exp (speed g * (t - q a)) =
      (1 - Real.exp (-(speed g * q a))) / speed g := by
    have hd (t : ℝ) : HasDerivAt (fun t => Real.exp (speed g * (t - q a)) / speed g)
        (Real.exp (speed g * (t - q a))) t := by
      have := (((hasDerivAt_id t).sub_const (q a)).const_mul (speed g)).exp.div_const (speed g)
      simpa [mul_div_assoc, hs.ne'] using this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous fun t => Real.exp (speed g * (t - q a))).intervalIntegrable _ _)]
    simp [sub_div]
  rw [he, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (inv_pos.mpr hs).le
  exact mul_le_of_le_one_right (Real.exp_pos _).le (sub_le_self _ (Real.exp_pos _).le)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
end
