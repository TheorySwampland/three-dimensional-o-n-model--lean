module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Reference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Charge against the pure Gaussian reference. It is bounded by one
half of the posterior prediction energy at the final precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher

open MeasureTheory Filter Finset
open Stress.Fixed.Construction.Posterior.Precision
open scoped Topology

open ProbabilityTheory StatisticalMechanics.FixedCenter.Five

variable {Ω K : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [CompactSpace Ω] [OpensMeasurableSpace Ω] [Fintype K]
    {S : K → Ω → ℝ} (μ : ProbabilityMeasure Ω)

def charge (μ : ProbabilityMeasure Ω) (S : K → Ω → ℝ) :=
  ∫ p, Real.log (Heat.density μ.toMeasure (signal S) 1 (report S p) /
    Heat.pdf 1 0 (report S p)) ∂μ.toMeasure.prod (Heat.noise K)

private def term (S : K → Ω → ℝ) (i : K) (p : Sample Ω K) :=
  S i p.1 * p.2 i + S i p.1 ^ 2 / 2

omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] in
private theorem noise_log (S : K → Ω → ℝ) (p : Sample Ω K) :
    Real.log (Heat.pdf 1 0 (report S p)) =
      logOutput μ (0 : K → Ω → ℝ) p - ∑ i, term S i p := by
  have hz (y : K → ℝ) : Real.log (Heat.pdf 1 0 y) =
      Real.log (normalizer K) - (∑ i, y i ^ 2) / 2 := by
    have he := pdf_eq (0 : K → Unit → ℝ) y ()
    rw [show signal (0 : K → Unit → ℝ) () = 0 from rfl] at he
    rw [he, Stress.Fixed.Construction.Posterior.likelihood, Real.log_mul (normalizer_pos _).ne'
      (Real.exp_ne_zero _), Real.log_exp]
    simp only [Pi.zero_apply, sub_zero]
    ring

  have he : logOutput μ (0 : K → Ω → ℝ) p = Real.log (Heat.pdf 1 0 p.2) := by
    have h : report (0 : K → Ω → ℝ) p = p.2 := by
      funext i
      simp [report_apply]
    rw [logOutput, h, Heat.density]
    simp only [show signal (0 : K → Ω → ℝ) = fun _ => 0 from rfl, integral_const,
      probReal_univ, one_smul]
  rw [he, hz, hz, ← sub_add_eq_sub_sub, sub_right_inj, sum_div, sum_div, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [report_apply, term]
  ring

private theorem term_mean (hs : ∀ i, Continuous (S i)) (i : K) :
    Integrable (term S i) (μ.toMeasure.prod (Heat.noise K)) ∧
      (∫ p, term S i p ∂μ.toMeasure.prod (Heat.noise K)) =
        (∫ x, S i x ^ 2 ∂μ.toMeasure) / 2 := by
  have he := measurePreserving_eval (fun _ : K => gaussianReal 0 1) i
  have hg : Integrable (fun z : K → ℝ => z i) (Heat.noise K) :=
    he.integrable_comp_of_integrable
      (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1))
  have hz : (∫ z : K → ℝ, z i ∂Heat.noise K) = 0 := by
    have h := integral_map he.aemeasurable (f := id) measurable_id.aestronglyMeasurable
    rw [he.map_eq] at h
    exact h.symm.trans integral_id_gaussianReal
  have ha := ((hs i).integrable_of_hasCompactSupport
    (μ := μ.toMeasure) (.of_compactSpace _)).mul_prod hg

  have hb : Integrable (fun p : Sample Ω K => S i p.1 ^ 2 / 2)
      (μ.toMeasure.prod (Heat.noise K)) :=
    ((((hs i).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)).comp_fst
      (Heat.noise K)).div_const _
  refine ⟨ha.add hb, ?_⟩
  unfold term
  rw [integral_add ha hb, integral_prod_mul (S i) (fun z : K → ℝ => z i),
    hz, mul_zero, zero_add, integral_div,
    integral_fun_fst (fun x => S i x ^ 2), probReal_univ, one_smul]

theorem charge_formula (hs : ∀ i, Continuous (S i)) :
    charge μ S = energy μ S - energy μ (0 : K → Ω → ℝ) +
      (∑ i, ∫ x, S i x ^ 2 ∂μ.toMeasure) / 2 := by
  have hz : ∀ i, Continuous ((0 : K → Ω → ℝ) i) := fun _ => continuous_const
  have h₀ := integrable_logOutput μ hz
  have hc := measurable_signal (fun i => (hs i).measurable)
  have hi : Integrable (fun p => ∑ i, term S i p) (μ.toMeasure.prod (Heat.noise K)) :=
    integrable_finsetSum _ fun i _ => (term_mean μ hs i).1
  have hne (p : Sample Ω K) :
      Real.log (Heat.density μ.toMeasure (signal S) 1 (report S p) /
        Heat.pdf 1 0 (report S p)) =
      logOutput μ S p - logOutput μ (0 : K → Ω → ℝ) p + ∑ i, term S i p := by
    rw [Real.log_div (Heat.density_pos μ.toMeasure hc zero_lt_one _).ne'
      (Heat.pdf_pos zero_lt_one _ _).ne', noise_log μ S]
    unfold logOutput
    ring

  unfold charge
  simp_rw [hne]
  have hj : Integrable (fun p => logOutput μ S p - logOutput μ (0 : K → Ω → ℝ) p)
      (μ.toMeasure.prod (Heat.noise K)) := (integrable_logOutput μ hs).sub h₀
  rw [integral_add hj hi, integral_sub (integrable_logOutput μ hs) h₀,
    integral_finsetSum _ (fun i _ => (term_mean μ hs i).1), sum_div]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => (term_mean μ hs i).2)

private theorem antitone (hs : ∀ i, Continuous (S i)) (i : K) :
    AntitoneOn (fun t => risk μ (draw S (fun _ => t)) (S i)) (Set.Ici 0) := by
  let A := fun t : ℝ => draw S (fun _ => t)
  have h : Line A S := by
    constructor
    · exact fun j => continuous_fst.mul ((hs j).comp continuous_snd)
    · exact hs
    · intro t j ω
      simpa only [A, draw, one_mul] using! (hasDerivAt_id' t).mul_const (S j ω)
  have hd := h.risk_derivative μ (hs i)
  have hc : Continuous fun t => risk μ (A t) (S i) :=
    continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) hc.continuousOn
    (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => ?_)
  have ht' : 0 ≤ t := interior_subset ht
  refine neg_nonpos.mpr (mul_nonneg zero_le_two (sum_nonneg fun j _ =>
    integral_nonneg fun p => ?_))
  have hA : A t j = fun x => t * S j x := rfl
  rw [hA, cov_const_mul_right, mul_assoc]
  exact mul_nonneg ht' (mul_self_nonneg _)

theorem charge_le (hs : ∀ i, Continuous (S i)) :
    charge μ S ≤ (∑ i, ∫ p, mean μ S (S i) p ^ 2 ∂μ.toMeasure.prod (Heat.noise K)) / 2 := by
  have h : ∀ t, curve S 0 1 t = draw S (fun _ => Real.sqrt t) := by
    intro t
    funext i x
    simp [curve, draw, amplitude]
  have hz : curve S 0 1 0 = 0 := by rw [h]; funext i x; simp [draw]
  have ho : curve S 0 1 1 = S := by rw [h]; funext i x; simp [draw]
  have hsqrt : draw S (fun _ => Real.sqrt 1) = S := (h 1).symm.trans ho
  have he := integral_total μ hs (u := 0) (v := 1) (by exact le_rfl) zero_le_one
  rw [hz, ho] at he
  have hi : ∑ i, risk μ S (S i) ≤ ∫ t in (0:ℝ)..1, total μ S 0 1 t := by
    have hn : IntervalIntegrable (fun _ => ∑ i, risk μ S (S i)) volume 0 1 :=
      intervalIntegrable_const
    have hm := intervalIntegral.integral_mono_on zero_le_one hn
      ((total_continuous μ hs 0 1).intervalIntegrable _ _) (fun t ht => by
        apply sum_le_sum
        intro i _
        simp only [Pi.one_apply, one_mul]
        have hk := antitone μ hs i (Real.sqrt_nonneg t) (Real.sqrt_nonneg 1)
          (Real.sqrt_le_sqrt ht.2)
        dsimp only at hk
        rw [hsqrt] at hk
        rw [h]
        exact hk)
    simpa using hm
  have hh (i : K) := risk_reference μ hs (hs i) 0
  have hk := sum_congr (s₁ := univ) rfl (fun i _ => hh i)
  simp only [sub_zero, sum_add_distrib] at hk
  rw [charge_formula μ hs]
  linarith only [hk, he, hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher
end
