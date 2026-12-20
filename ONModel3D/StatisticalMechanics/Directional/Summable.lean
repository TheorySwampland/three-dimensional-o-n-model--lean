module

public import ONModel3D.StatisticalMechanics.Directional.Buffer
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Linarith

/-! Summable fixed-window errors and almost sure exponential decay
along the box exhaustion. See ising-ii/random.md, lines 32 and 112. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter MeasureTheory
open scoped Topology ENNReal

theorem box_le_depth_add (L : ℕ) (x : Site) : L ≤ depth (box L) x + steps 0 x := by
  obtain ⟨y, hy, he⟩ := exists_depth (box L) x
  by_contra! h
  apply hy
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have ht := (coord_le_steps 0 y i).trans (steps_triangle 0 x y)
  rw [Pi.zero_apply] at ht
  omega

theorem summable_weighted_error (C : ℝ) {c r : ℝ} (hc : 0 < c) (hr : r < c)
    (S : Finset Site) :
    Summable (fun L : ℕ => Real.exp (r * L) * error C c (box L) S) := by
  have hs (i : Site) : Summable (fun L : ℕ =>
      Real.exp (r * L) * Real.exp (-c * (depth (box L) i : ℝ))) := by
    refine ((Real.summable_exp_nat_mul_iff.mpr (sub_neg.mpr hr)).mul_left
      (Real.exp (c * steps 0 i))).of_nonneg_of_le (fun _ => by positivity) fun L => ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hd : (L : ℝ) ≤ (depth (box L) i : ℝ) + steps 0 i := by
      exact_mod_cast box_le_depth_add L i
    linarith only [mul_le_mul_of_nonneg_left hd hc.le]
  simp only [error, mul_left_comm (Real.exp _ : ℝ) C, Finset.mul_sum]
  exact summable_sum fun i _ => (hs i).mul_left C

theorem summable_error (C : ℝ) {c : ℝ} (hc : 0 < c) (S : Finset Site) :
    Summable (fun L => error C c (box L) S) := by
  simpa only [zero_mul, Real.exp_zero, one_mul] using summable_weighted_error C hc hc S

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {C c : ℝ} {S : Finset Site} {f : ℕ → X → ℝ}

theorem ae_exp_of_eventually_integral_le_error (hc : 0 < c) (hf : ∀ n x, 0 ≤ f n x)
    (hi : ∀ n, Integrable (f n) μ)
    (he : ∀ᶠ n in atTop, (∫ x, f n x ∂μ) ≤ error C c (box n) S) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, f n x ≤ Real.exp (-(c/2) * n) := by
  let E (n : ℕ) := {x | Real.exp (-(c/2) * n) ≤ f n x}
  have hs : Summable (fun n => μ.real (E n)) := by
    apply (summable_weighted_error C hc (half_lt_self hc) S).of_norm_bounded_eventually_nat
    filter_upwards [he] with n hn
    rw [Real.norm_of_nonneg measureReal_nonneg]
    have h : Real.exp (-(c/2) * n) * μ.real (E n) ≤ error C c (box n) S :=
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hf n)) (hi n) _).trans hn
    rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h
    exact h
  have ht : (∑' n, μ (E n)) ≠ ∞ := by
    simpa only [ofReal_measureReal (measure_ne_top μ _)] using hs.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem ht] with x hx
  filter_upwards [hx] with n hn
  exact (lt_of_not_ge hn).le

theorem ae_exp_of_integral_le_error (hc : 0 < c) (hf : ∀ n x, 0 ≤ f n x)
    (hi : ∀ n, Integrable (f n) μ)
    (he : ∀ n, (∫ x, f n x ∂μ) ≤ error C c (box n) S) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, f n x ≤ Real.exp (-(c/2) * n) :=
  ae_exp_of_eventually_integral_le_error hc hf hi (Eventually.of_forall he)

theorem ae_tendsto_of_integral_le_error (hc : 0 < c) (hf : ∀ n x, 0 ≤ f n x)
    (hi : ∀ n, Integrable (f n) μ)
    (he : ∀ n, (∫ x, f n x ∂μ) ≤ error C c (box n) S) :
    ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => Real.exp (-(c/2) * n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hc))
  filter_upwards [ae_exp_of_integral_le_error hc hf hi he] with x hx
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => hf n x) hx

end QFTModel.ONModel3D.StatisticalMechanics.Directional
