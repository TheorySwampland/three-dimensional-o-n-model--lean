module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Integral
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Analytic dependence in the norm of normal measures. The
integrands need only be measurable on the underlying sample space.
In particular, the map from the parameters to individual Dirac
masses need not be strongly measurable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial

open MeasureTheory Network Filter Real
open scoped Topology

variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} {a l : Ω → ℝ} {σ t : ℝ}

private theorem expansion (y : ℝ) : HasSum (fun n : ℕ => y^n / n.factorial) (exp y) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp _

def coefficient (a l : Ω → ℝ) (n : ℕ) (x : Ω) := a x * (l x)^n / n.factorial

theorem measurable_coefficient (ha : Measurable a) (hl : Measurable l) (n : ℕ) :
    Measurable (coefficient a l n) :=
  (ha.mul (hl.pow_const n)).div_const _

omit [MeasurableSpace Ω] in
theorem coeff_abs (h₀ : ∀ x, 0 ≤ l x) (x : Ω) (n : ℕ) :
    |coefficient a l n x| = coefficient (fun y => |a y|) l n x := by
  simp only [coefficient,abs_div,abs_mul,abs_pow,abs_of_nonneg (h₀ x),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]

omit [MeasurableSpace Ω] in
theorem series (a l : Ω → ℝ) (x : Ω) (t : ℝ) :
    HasSum (fun n => t^n * coefficient a l n x) (a x * exp (t*l x)) := by
  refine ((expansion (t*l x)).mul_left (a x)).congr_fun fun n => ?_
  unfold coefficient
  rw [mul_pow]
  ring

omit [MeasurableSpace Ω] in
theorem coeff_le (h₀ : ∀ x, 0 ≤ l x) (x : Ω) (n : ℕ) (ht : 0 ≤ t) :
    t^n * |coefficient a l n x| ≤ |a x| * exp (t*l x) := by
  rw [coeff_abs h₀]
  have hs := series (fun y => |a y|) l x t
  refine (hs.summable.le_tsum n ?_).trans_eq hs.tsum_eq
  intro j _
  unfold coefficient
  have := h₀ x
  positivity

variable (ha : Measurable a) (hl : Measurable l) (h₀ : ∀ x, 0 ≤ l x)
    (hσ : 0 < σ) (hi : Integrable (fun x => |a x| * exp (σ*l x)) μ)

include ha hl h₀ hσ hi in
theorem integrable_coefficient (n : ℕ) : Integrable (coefficient a l n) μ := by
  refine (hi.const_mul (σ^n)⁻¹).mono' (measurable_coefficient ha hl n).aestronglyMeasurable ?_
  refine .of_forall fun x => ?_
  rw [Real.norm_eq_abs,← div_eq_inv_mul,le_div_iff₀' (pow_pos hσ n)]
  exact coeff_le h₀ x n hσ.le

include ha hl h₀ hi in
theorem integrate_series (ht : |t| ≤ σ) :
    HasSum (fun n => t^n * ∫ x, coefficient a l n x ∂μ)
      (∫ x, a x * exp (t*l x) ∂μ) := by
  let b := fun n x => |t|^n * |coefficient a l n x|
  have hb (x) : HasSum (fun n => b n x) (|a x| * exp (|t| * l x)) := by
    simpa only [b,coeff_abs h₀] using series (fun y => |a y|) l x |t|
  have hint : Integrable (fun x => ∑' n, b n x) μ := by
    simp_rw [fun x => (hb x).tsum_eq]
    refine hi.mono' (ha.abs.mul ((hl.const_mul _).exp)).aestronglyMeasurable ?_
    refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht (h₀ x)))
      (abs_nonneg _)
  simp_rw [← integral_const_mul]
  refine hasSum_integral_of_dominated_convergence b
    (fun n => (measurable_const.mul (measurable_coefficient ha hl n)).aestronglyMeasurable)
    (fun n => .of_forall fun x => ?_) (.of_forall fun x => (hb x).summable) hint
    (.of_forall fun x => series a l x t)
  simp only [b,Real.norm_eq_abs,abs_mul,abs_pow,le_refl]

include ha hl h₀ hσ hi in
theorem analytic_measure (Δ : ℝ) (f : Ω → Λ) (hf : Measurable f) :
    ∃ Y : ℝ → N Λ, AnalyticAt ℝ Y Δ ∧ ∀ d : ℝ, |d-Δ| ≤ σ → ∀ u : Table.Map Λ,
      N.eval Λ (Y d) u = ∫ x, a x * exp ((d-Δ)*l x) * u (f x) ∂μ := by
  let c := fun n => N.weighted (integrable_coefficient ha hl h₀ hσ hi n) f hf
  let Y := fun d : ℝ => ∑' n, (d-Δ)^n • c n
  have hs (t : ℝ) (ht : |t| ≤ σ) : Summable (fun n => t^n • c n) := by
    have h := integrate_series ha.abs hl h₀ (μ := μ) (σ := σ)
      (by simpa only [abs_abs] using hi) (t := |t|) (by rwa [abs_abs])
    refine .of_norm_bounded h.summable fun n => ?_
    rw [norm_smul,Real.norm_eq_abs,abs_pow]
    refine mul_le_mul_of_nonneg_left ((N.weighted_bound _ _ _).trans_eq ?_) (by positivity)
    simp_rw [coeff_abs h₀]
  refine ⟨Y,?_,?_⟩
  · let p : FormalMultilinearSeries ℝ ℝ (N Λ) :=
      fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c n)
    refine ⟨p,hasFPowerSeriesAt_iff'.mpr ?_⟩
    filter_upwards [Metric.ball_mem_nhds Δ hσ] with d hd
    have ht : |d-Δ| ≤ σ := by simpa only [Real.dist_eq] using (Metric.mem_ball.mp hd).le
    have he (n) : p.coeff n = c n := by simp [p,FormalMultilinearSeries.coeff]
    simp only [he]
    exact (hs _ ht).hasSum
  intro d hd u
  let b (x : Ω) := a x * u (f x)
  have hb : Measurable b := ha.mul ((Table.measurable u).comp hf)
  have hb' : Integrable (fun x => |b x| * exp (σ*l x)) μ := by
    refine (hi.mul_const ‖u‖).mono' (hb.abs.mul ((hl.const_mul _).exp)).aestronglyMeasurable ?_
    refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (by positivity),show b x = a x * u (f x) from rfl,abs_mul,mul_right_comm]
    exact mul_le_mul_of_nonneg_left (Table.norm_eval_le u _) (by positivity)
  let L := (ContinuousLinearMap.apply ℝ ℝ u).comp (N.eval Λ)
  have hh := L.hasSum (hs _ hd).hasSum
  have ht := integrate_series hb hl h₀ hb' hd
  refine (hh.unique (ht.congr_fun fun n => ?_)).trans ?_
  · simp only [L,map_smul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
      c,N.eval_weighted,smul_eq_mul]
    refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun x => ?_))
    unfold coefficient b
    ring
  exact integral_congr_ae (.of_forall fun x => mul_right_comm (a x) _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial
end
