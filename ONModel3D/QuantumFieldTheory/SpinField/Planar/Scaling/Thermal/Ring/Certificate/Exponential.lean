module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Separation
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Expansion
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The normalized decay estimate has no dependence on the Taylor
order. Thus it applies to every finite star strength, before the star
is allowed to become a hard constraint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram NonGaussian Dipole
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped ComplexConjugate Topology

variable {A : Finset Site} {a : Site} {n : Normal} {p : ℕ → ℤ} {t β : ℝ}

private noncomputable def taylor (k : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range k, x ^ j / (j.factorial : ℝ)

private theorem taylor_bound (k : ℕ) (x : ℝ) : ‖taylor k x‖ ≤ Real.exp ‖x‖ := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_div, norm_pow, Real.norm_natCast]
  have h := Critical.exp_series ‖x‖
  exact (h.summable.sum_le_tsum (Finset.range k) fun i _ => by positivity).trans_eq h.tsum_eq

private noncomputable def approx (A : Finset Site) (a : Site) (t : ℝ) (k : ℕ) : Reading :=
  fun σ => (phase σ a : ℂ) * taylor k (t * score A a (phase σ))

private theorem charged_approx (ha : a ∈ A) (ht : 0 ≤ t) (k : ℕ) :
    Charged A (approx A a t k) := by
  have hp (i : ℕ) : Charged A (fun σ =>
      (phase σ a : ℂ) * ((t * score A a (phase σ) : ℝ) : ℂ)^i) := by
    induction i with
    | zero => simpa only [pow_zero, mul_one] using charged_point ha
    | succ i ih =>
      simp only [pow_succ, ← mul_assoc]
      simp only [Complex.ofReal_mul] at ih ⊢
      simpa only [mul_assoc] using (ih.scale ht).score_mul ha
  unfold approx taylor
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Complex.ofReal_zero, mul_zero]
    exact .zero
  | succ k ih =>
    have h := (hp k).scale (show 0 ≤ (k.factorial : ℝ)⁻¹ by positivity)
    simp only [Finset.sum_range_succ, Complex.ofReal_add, mul_add]
    simpa only [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]
      using! ih.add h

private theorem approx_tendsto (A : Finset Site) (a : Site) (t : ℝ) (σ : SpinConfiguration 2) :
    Tendsto (fun k => approx A a t k σ) atTop (𝓝 (mark A a t σ)) :=
  ((Critical.exp_series (t * score A a (phase σ))).tendsto_sum_nat.ofReal).const_mul _

private theorem echo_tendsto (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : Normal)
    (l : ℤ) (ha : a ∈ A) (ht : 0 ≤ t) :
    Tendsto (fun k => echo ν n l (approx A a t k)) atTop (𝓝 (echo ν n l (mark A a t))) := by
  let B (σ : SpinConfiguration 2) := Real.exp ‖t * score A a (phase σ)‖
  have hB : Continuous B :=
    (((continuous_score A a).comp continuous_phase).const_mul t).norm.rexp
  have hb (k : ℕ) (σ : SpinConfiguration 2) : ‖approx A a t k σ‖ ≤ B σ := by
    rw [approx, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real]
    exact taylor_bound _ _
  refine tendsto_integral_of_dominated_convergence
    (fun σ => B σ * B (σ ∘ n.mirror l)) ?_ ?_ ?_ ?_
  · intro k
    have hc := (charged_approx ha ht k).continuous
    exact (Complex.continuous_re.comp (hc.mul
      (Complex.continuous_conj.comp (Reflection.complex_continuous hc n l)))).aestronglyMeasurable
  · exact (hB.mul (hB.comp (continuous_pi fun x =>
      continuous_apply (n.mirror l x)))).integrable_of_hasCompactSupport (.of_compactSpace _)
  · intro k
    filter_upwards with σ
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hb k _) (hb k _) (norm_nonneg _) (Real.exp_pos _).le
  · filter_upwards with σ
    exact Complex.continuous_re.continuousAt.tendsto.comp ((approx_tendsto A a t σ).mul
      (Complex.continuous_conj.continuousAt.tendsto.comp
        (approx_tendsto A a t (σ ∘ n.mirror l))))

theorem Track.mark_decay (hp : Track n A p) (hβ : β ∈ Set.Ioc 0 betaChi)
    (ha : a ∈ A) (ht : 0 ≤ t) (j : ℕ) :
    echo (XY.freeState β) n (p j) (mark A a t) ≤
      echo (XY.freeState β) n (p 0) (mark A a t) * Real.exp (-(j:ℝ) * m β) :=
  le_of_tendsto_of_tendsto (echo_tendsto _ _ _ ha ht)
    ((echo_tendsto _ _ _ ha ht).mul_const _)
    (Eventually.of_forall fun k => (charged_approx ha ht k).decay hp hβ j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate
