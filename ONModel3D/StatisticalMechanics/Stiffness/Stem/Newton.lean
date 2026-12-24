module

public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Moment
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonIntegrable
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Two separated windows of a transverse coordinate in an ordered phase. The
mean of the product of the two window sums has the order R^5 of the Newton
kernel, and the mean square of the product has the order R^10, from the
Goldstone limit with all moments, continuity/stem.md section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter MeasureTheory QFTInfra.Foundation PhaseDiagram
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.OrderedPhase.Spectral (probe probe_apply)
open Critical (RealTest)
open Amplitude (moment projector hasSum_reading exists_tendsto_moment ergodic_of_phase)
open scoped InnerProductSpace Topology

/-- The Newton pairing of nonnegative tests with separate supports is positive. -/
theorem newtonPair_pos {f g : RealTest} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) {a b : Point 2}
    (ha : 0 < f a) (hb : 0 < g b) (hd : ∀ x y, 0 < f x → 0 < g y → x ≠ y) :
    0 < newtonPair f g := by
  let F (p : Point 2 × Point 2) := f p.1 * g p.2 / (4 * Real.pi * Real.sqrt
    (∑ i, (p.1 i - p.2 i) ^ 2))
  have hF (p) : 0 ≤ F p := div_nonneg (mul_nonneg (hf _) (hg _)) (by positivity)
  have hi : Integrable F := by
    have h := (integrable_newton_product f g).div_const (4 * Real.pi)
    refine h.congr (ae_of_all _ fun p => ?_)
    simp only [F, abs_of_nonneg (mul_nonneg (hf p.1) (hg p.2))]
    rw [div_div, mul_comm (Real.sqrt _)]
  change 0 < ∫ p, F p
  rw [integral_pos_iff_support_of_nonneg hF hi]
  let U : Set (Point 2 × Point 2) := {p | 0 < f p.1 ∧ 0 < g p.2}
  have hU : IsOpen U := (isOpen_lt continuous_const (f.continuous.comp continuous_fst)).inter
    (isOpen_lt continuous_const (g.continuous.comp continuous_snd))
  refine (hU.measure_pos volume ⟨(a, b), ha, hb⟩).trans_le (measure_mono fun p hp => ?_)
  have hs : 0 < ∑ i, (p.1 i - p.2 i) ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hd p.1 p.2 hp.1 hp.2)
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _,
      sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
  exact (div_pos (mul_pos hp.1 hp.2) (mul_pos (by positivity) (Real.sqrt_pos.mpr hs))).ne'

/-- A smooth test around a point with a given radius. -/
def bump (c : Point 2) {r : ℝ} (hr : 0 < r) : RealTest :=
  let b : ContDiffBump c := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  b.hasCompactSupport.toSchwartzMap b.contDiff

theorem bump_nonneg (c : Point 2) {r : ℝ} (hr : 0 < r) (x : Point 2) : 0 ≤ bump c hr x :=
  ContDiffBump.nonneg' _ x

theorem bump_le_one (c : Point 2) {r : ℝ} (hr : 0 < r) (x : Point 2) : bump c hr x ≤ 1 :=
  ContDiffBump.le_one _

theorem bump_center (c : Point 2) {r : ℝ} (hr : 0 < r) : 0 < bump c hr c := by
  have h : bump c hr c = 1 := ContDiffBump.one_of_mem_closedBall _
    (Metric.mem_closedBall_self (half_pos hr).le)
  rw [h]
  exact one_pos

theorem bump_support {c : Point 2} {r : ℝ} {hr : 0 < r} {x : Point 2} (h : 0 < bump c hr x) :
    dist x c < r := by
  by_contra hn
  have h0 : bump c hr x = 0 := ContDiffBump.zero_of_le_dist _ (not_lt.mp hn)
  exact h.ne' h0

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The sum of one coordinate against a sampled test. -/
def windowSum (u : SpinSpace N) (R : Scale) (f : RealTest) (σ : SpinConfiguration N) : ℝ :=
  ∑' x : Site, f (samplePoint R x) * ⟪u, (σ x).val⟫_ℝ

/-- The first and second moment of the product of two windows. -/
theorem exists_window (hβ : 0 < β) (hν : IsPhase β ν) (hm : 0 < spontaneousMagnetization N β)
    {e : Spin N} (he : magnetization ν = spontaneousMagnetization N β • e.val) {u : Spin N}
    (hu : ⟪u.val, e.val⟫_ℝ = 0) (f g : RealTest) (hfg : 0 < newtonPair f g) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ R : Scale in atTop,
      c * R.val ^ 5 ≤ ∫ σ, windowSum u.val R f σ * windowSum u.val R g σ ∂ν.toMeasure ∧
        ∫ σ, (windowSum u.val R f σ * windowSum u.val R g σ) ^ 2 ∂ν.toMeasure ≤ C * R.val ^ 10 := by
  obtain ⟨A, hA, -, -, hlim⟩ := exists_tendsto_moment hβ hν e hm he
  obtain ⟨α, μ, F, -, -, -, hF, hfield, -⟩ :=
    goldstone_limit N β hβ ν (ergodic_of_phase hβ hν) _ hm e he
  have hF' : F = fun R => fluctuation (magnetization ν) R := by
    funext R
    rw [he]
    exact fluctuation_unique (hF R)
  subst hF'
  let a := directionTest u.val f
  let b := directionTest u.val g
  have h4 := (hfield.2 4 ![a, a, b, b]).2.2
  simp only [mixedMoment_fluctuation] at h4
  have h2 := hlim u.val u.val f g
  have hp : projector e u.val u.val = 1 := by
    rw [projector, hu, zero_mul, sub_zero, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  rw [hp, mul_one] at h2
  let D := mixedMoment μ ![a, a, b, b]
  have hpos : 0 < A * newtonPair f g := mul_pos hA hfg
  have hmag : ⟪u.val, magnetization ν⟫_ℝ = 0 := by rw [he, real_inner_smul_right, hu, mul_zero]
  have hw (R : Scale) (h : RealTest) (σ : SpinConfiguration N) : windowSum u.val R h σ =
      R.val ^ ((5 : ℝ) / 2) * fluctuation (magnetization ν) R σ (directionTest u.val h) := by
    have h1 := (hasSum_reading (ν := ν) u.val R h σ).tsum_eq
    rw [← h1, windowSum]
    refine tsum_congr fun x => ?_
    rw [probe_apply, inner_sub_right, hmag, sub_zero]
  have hR5 (R : Scale) : R.val ^ ((5 : ℝ) / 2) * R.val ^ ((5 : ℝ) / 2) = R.val ^ 5 := by
    rw [← Real.rpow_add R.property]
    norm_num
  refine ⟨A * newtonPair f g / 2, |D| + 1, by positivity, by positivity, ?_⟩
  filter_upwards [h2.eventually_const_le (half_lt_self hpos),
    h4.eventually_le_const ((le_abs_self D).trans_lt (lt_add_one _))] with R h5 h6
  constructor
  · have h7 : ∫ σ, windowSum u.val R f σ * windowSum u.val R g σ ∂ν.toMeasure =
        R.val ^ 5 * moment ν u.val u.val R f g := by
      rw [moment, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      simp only [hw]
      rw [mul_mul_mul_comm, hR5]
    rw [h7, mul_comm]
    exact mul_le_mul_of_nonneg_left h5 (pow_pos R.property 5).le
  · have h7 : ∫ σ, (windowSum u.val R f σ * windowSum u.val R g σ) ^ 2 ∂ν.toMeasure =
        R.val ^ 10 * ∫ σ, ∏ i, fluctuation (magnetization ν) R σ (![a, a, b, b] i) ∂ν.toMeasure := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      simp only [hw, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, a, b]
      rw [mul_mul_mul_comm, hR5]
      ring
    rw [h7, mul_comm]
    exact mul_le_mul_of_nonneg_right h6 (pow_pos R.property 10).le

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
