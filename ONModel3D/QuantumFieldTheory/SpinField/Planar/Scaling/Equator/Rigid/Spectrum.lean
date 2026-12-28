module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import UniqueCFT.Analysis.Multiplicative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The frequency bands can be chosen before the dilation. In the
logarithmic energy coordinate, a compact cutoff times a Laplace test
can be divided by the strictly positive window. Removing the cutoff
then identifies the axis two-point function directly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Filter MeasureTheory Set
open scoped Topology ContDiff

def laplace (σ : Measure ℝ) (r : ℝ) := ∫ x, Real.exp (-(r * x)) ∂σ

/-- Here w(y) is the squared Fourier window at energy exp(y). -/
def square (σ : Measure ℝ) (w : ℝ → ℝ) (s : ℝ) := ∫ x, w (s + Real.log x) ∂σ

def posterior (σ : Measure ℝ) (w ψ : ℝ → ℝ) (s : ℝ) :=
  (∫ x, w (s + Real.log x) * ψ (s + Real.log x) ∂σ) / square σ w s

structure Spectrum (σ : Measure ℝ) (w : ℝ → ℝ) : Prop where
  nonzero : NeZero σ
  energy : ∀ᵐ x ∂σ, 0 < x
  damp : ∀ r : ℝ, 0 < r → Integrable (fun x => Real.exp (-(r * x))) σ
  positive : ∀ y, 0 < w y
  smooth : ContDiff ℝ ∞ w
  finite : ∀ s, Integrable (fun x => w (s + Real.log x)) σ
  continuous : Continuous (square σ w)

variable {σ : Measure ℝ} {w : ℝ → ℝ} {r : ℝ}

theorem Spectrum.laplace_pos (h : Spectrum σ w) (hr : 0 < r) : 0 < laplace σ r := by
  have := h.nonzero
  exact integral_exp_pos (h.damp r hr)

theorem Spectrum.square_pos (h : Spectrum σ w) (s : ℝ) : 0 < square σ w s := by
  have := h.nonzero
  apply (integral_pos_iff_support_of_nonneg (fun x => (h.positive _).le) (h.finite s)).mpr
  have hs : Function.support (fun x => w (s + Real.log x)) = univ := by
    ext x
    exact iff_of_true (h.positive _).ne' (mem_univ _)
  rw [hs]
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

def cutoff (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨n + 1, n + 2, by positivity, by linarith⟩

def band (w : ℝ → ℝ) (r : ℝ) (n : ℕ) (y : ℝ) :=
  cutoff n y * (Real.exp (-(r * Real.exp y)) / w y)

theorem Spectrum.band_test (h : Spectrum σ w) (r : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (band w r n) ∧ HasCompactSupport (band w r n) := by
  have hs : ContDiff ℝ ∞ (fun y => Real.exp (-(r * Real.exp y)) / w y) :=
    (show ContDiff ℝ ∞ (fun y => Real.exp (-(r * Real.exp y))) by fun_prop).div
      h.smooth (fun y => (h.positive y).ne')
  exact ⟨(cutoff n).contDiff.mul hs, (cutoff n).hasCompactSupport.mul_right⟩

private def test (r : ℝ) (n : ℕ) (s x : ℝ) :=
  cutoff n (s + Real.log x) * Real.exp (-(r * Real.exp s * x))

private theorem test_le (r : ℝ) (n : ℕ) (s x : ℝ) :
    ‖test r n s x‖ ≤ Real.exp (-(r * Real.exp s * x)) := by
  unfold test
  rw [Real.norm_of_nonneg (mul_nonneg (cutoff n).nonneg (Real.exp_pos _).le)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (cutoff n).le_one

private theorem test_meas (r : ℝ) (n : ℕ) (s : ℝ) : Measurable (test r n s) := by
  unfold test
  exact ((cutoff n).continuous.measurable.comp (measurable_const.add Real.measurable_log)).mul
    (by fun_prop)

private theorem posterior_band (h : Spectrum σ w) (r : ℝ) (n : ℕ) (s : ℝ) :
    posterior σ w (band w r n) s = (∫ x, test r n s x ∂σ) / square σ w s := by
  unfold posterior
  congr 1
  apply integral_congr_ae
  filter_upwards [h.energy] with x hx
  simp only [band, test, Real.exp_add, Real.exp_log hx, ← mul_assoc]
  field_simp [(h.positive _).ne']

theorem Spectrum.continuous_band (h : Spectrum σ w) (hr : 0 < r) (n : ℕ) :
    Continuous (posterior σ w (band w r n)) := by
  simp_rw [funext (posterior_band h r n)]
  refine Continuous.div ?_ h.continuous (fun s => (h.square_pos s).ne')
  apply continuous_iff_continuousAt.mpr
  intro s
  apply continuousAt_of_dominated (F := test r n) _ _
    (h.damp (r * Real.exp (s - 1)) (by positivity))
  · filter_upwards with x
    exact ((cutoff n).continuous.comp (continuous_id.add continuous_const)).continuousAt.mul
      (by fun_prop)
  · exact Eventually.of_forall fun t => (test_meas r n t).aestronglyMeasurable
  · filter_upwards [lt_mem_nhds (show s - 1 < s by linarith)] with t ht
    filter_upwards [h.energy] with x hx
    apply (test_le r n t x).trans
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_of_lt ht)) hr.le) hx.le))

theorem Spectrum.band_limit (h : Spectrum σ w) (hr : 0 < r) (s : ℝ) :
    Tendsto (fun n => posterior σ w (band w r n) s) atTop
      (𝓝 (laplace σ (r * Real.exp s) / square σ w s)) := by
  simp_rw [posterior_band h]
  apply Tendsto.div_const
  refine tendsto_integral_of_dominated_convergence
    (F := fun n => test r n s) _ (fun n => (test_meas r n s).aestronglyMeasurable)
    (h.damp _ (mul_pos hr (Real.exp_pos s))) (fun n => Eventually.of_forall (test_le r n s)) ?_
  filter_upwards with x
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (dist (s + Real.log x) 0)] with n hn
  have hi : s + Real.log x ∈ Metric.closedBall (0 : ℝ) (cutoff n).rIn :=
    Metric.mem_closedBall.mpr (hn.trans (le_add_of_nonneg_right zero_le_one))
  rw [test, (cutoff n).one_of_mem_closedBall hi, one_mul]

/-- Constancy of normalized smooth bands gives one exponent for all
radii and all window norms. No a priori homogeneity is used. -/
theorem Spectrum.power (h : Spectrum σ w)
    (hc : ∀ r : ℝ, 0 < r → ∀ n s t, posterior σ w (band w r n) s =
      posterior σ w (band w r n) t) :
    ∃ q : ℝ, (∀ t > (0 : ℝ), laplace σ t = laplace σ 1 * t ^ (-q)) ∧
      ∀ s, square σ w s = square σ w 0 * Real.exp (s * -q) := by
  let R := fun s => square σ w s / square σ w 0
  have h0 := h.square_pos 0
  have he (r : ℝ) (hr : 0 < r) (s : ℝ) : laplace σ (r * Real.exp s) = laplace σ r * R s := by
    have hlim := tendsto_nhds_unique ((h.band_limit hr s).congr
      (fun n => hc r hr n s 0)) (h.band_limit hr 0)
    rw [Real.exp_zero, mul_one] at hlim
    rw [(div_eq_iff (h.square_pos s).ne').mp hlim]
    unfold R
    ring
  have hg (s : ℝ) : laplace σ (Real.exp s) = laplace σ 1 * R s := by
    simpa only [one_mul] using he 1 one_pos s
  have hmul (s t : ℝ) : R (s + t) = R s * R t := by
    apply mul_left_cancel₀ (h.laplace_pos one_pos).ne'
    rw [← hg, Real.exp_add, he _ (Real.exp_pos s), hg, mul_assoc]
  obtain ⟨a, ha⟩ := UniqueCFT.exists_exp_of_measurable_mul R
    (h.continuous.div_const _).measurable (fun s => div_pos (h.square_pos s) h0) hmul
  refine ⟨-a, ?_, ?_⟩
  · intro t ht
    simpa only [ha, Real.exp_log ht, neg_neg, Real.rpow_def_of_pos ht] using hg (Real.log t)
  · intro s
    rw [neg_neg, ← ha, mul_div_cancel₀ _ h0.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
