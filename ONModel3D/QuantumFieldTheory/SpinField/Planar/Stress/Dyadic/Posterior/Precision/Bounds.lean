module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Bayes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Line

/-! Uniform domination of the two sampled derivatives by an integrable noise envelope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision

variable {Ω K : Type} [MeasurableSpace Ω] [Fintype K]
    {μ : ProbabilityMeasure Ω} {S V : K → Ω → ℝ} {X Y : Ω → ℝ}

variable {P : Measure Ω} [IsProbabilityMeasure P] {D B : ℝ}

theorem abs_mean (P : Measure Ω) [IsProbabilityMeasure P] (hx : ∀ x, |X x| ≤ D) :
    |∫ x, X x ∂P| ≤ D := by
  rw [← Real.norm_eq_abs]
  simpa only [probReal_univ, mul_one] using!
    norm_integral_le_of_norm_le_const (μ := P) (f := X)
      (.of_forall fun x => (Real.norm_eq_abs _).le.trans (hx x))

theorem abs_centered (P : Measure Ω) [IsProbabilityMeasure P] (hx : ∀ x, |X x| ≤ D) (x : Ω) :
    |centered P X x| ≤ 2 * D := by
  rw [centered, two_mul]
  exact (abs_sub _ _).trans (add_le_add (hx x) (abs_mean P hx))

theorem abs_covariance (P : Measure Ω) [IsProbabilityMeasure P]
    (hx : ∀ x, |X x| ≤ D) (hy : ∀ x, |Y x| ≤ B) :
    |covariance P X Y| ≤ 2 * (D * B) := by
  rw [covariance, two_mul]
  refine (abs_sub _ _).trans (add_le_add (abs_mean P fun x => ?_) ?_)
  · rw [abs_mul]
    exact mul_le_mul (hx x) (hy x) (abs_nonneg _) ((abs_nonneg _).trans (hx x))
  rw [abs_mul]
  exact mul_le_mul (abs_mean P hx) (abs_mean P hy) (abs_nonneg _)
    ((abs_nonneg _).trans (abs_mean P hx))

def envelope (C : K → ℝ) (p : Sample Ω K) : ℝ :=
  ∑ i, (2 * C i + |p.2 i|) * (2 * C i)

theorem envelope_integrable (μ : ProbabilityMeasure Ω) (C : K → ℝ) :
    Integrable (envelope C) (μ.toMeasure.prod (Heat.noise K)) := by
  refine integrable_finsetSum _ fun i _ => ?_
  exact ((integrable_const _).add
    (((Heat.integrable_noise K).eval i).abs.comp_snd μ.toMeasure)).mul_const _

omit [MeasurableSpace Ω] in
theorem slope_bound {C : K → ℝ} (h : ∀ i x, |S i x| ≤ C i ∧ |V i x| ≤ C i)
    (p : Sample Ω K) (z : Ω) :
    |slope S V (report S p) p.1 z| ≤ envelope C p := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, report_apply]
  have ha := (abs_sub _ _).trans (add_le_add
    ((abs_add_le (S i p.1) (p.2 i)).trans (add_le_add (h i p.1).1 le_rfl)) (h i z).1)
  have hb := (abs_sub _ _).trans (add_le_add (h i z).2 (h i p.1).2)
  simp only [two_mul]
  exact mul_le_mul (ha.trans_eq (by ring)) hb (abs_nonneg _) ((abs_nonneg _).trans
    (ha.trans_eq (by ring)))

theorem drift_bound (P : Measure Ω) [IsProbabilityMeasure P] {C : K → ℝ}
    (h : ∀ i x, |S i x| ≤ C i ∧ |V i x| ≤ C i) (p : Sample Ω K) :
    |drift P S V (report S p) p.1| ≤ envelope C p :=
  abs_mean P (slope_bound h p)

theorem gainSlope_bound (P : Measure Ω) [IsProbabilityMeasure P] {C : K → ℝ}
    (h : ∀ i x, |S i x| ≤ C i ∧ |V i x| ≤ C i)
    (hX : ∀ x, |X x| ≤ D) (p : Sample Ω K) :
    |gainSlope P S V X (report S p) p.1| ≤ 2 * (2 * D * (2 * D * envelope C p)) := by
  have hx := abs_centered P hX
  have hd := (abs_nonneg _).trans (hx p.1)
  unfold gainSlope
  rw [abs_mul, abs_of_pos zero_lt_two, abs_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_mul (hx _) (abs_mean P ?_) (abs_nonneg _) hd)
    zero_le_two
  intro z
  rw [abs_mul]
  exact mul_le_mul (hx _) (slope_bound h p z) (abs_nonneg _) hd

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
