module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Average.Cell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Average.Limit
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The window integral of the scale averages and the increment of the lattice
moment, summable/laplacian.md. Their difference gains one scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory QFTInfra.Foundation
open Radial (rad square mem_box_iff rad_sq_le_square)

/-- The window integral of one scale average. -/
def mass (D : Site → ℝ) (i : ℕ) : ℝ :=
  ∫ x : Point 2, layer D (ray x) i * bump (∑ k, x k^2)

/-- The window at one radius, over unit cells. -/
def ring (D : Site → ℝ) (t : ℝ) : ℝ :=
  ∫ y : Point 2, D (cell y) * bump ((∑ k, y k^2)/t^2)

/-- The increment of a lattice moment. -/
def lattice (D : Site → ℝ) (i : ℕ) : ℝ :=
  ∫ t in (2:ℝ)^i..2^(i+1), t * ∑ x ∈ box (2^(i+2)), D x * bump (square x/t^2)

variable {D : Site → ℝ}

theorem Decaying.integrable_prod (h : Decaying D) (i : ℕ) :
    Integrable (fun p : Point 2 × ℝ => p.2^4 * D (ray p.1 p.2) * bump (∑ k, p.1 k^2))
      ((volume : Measure (Point 2)).prod (volume.restrict (Set.Ioc ((2:ℝ)^i) (2^(i+1))))) := by
  obtain ⟨M,hM,hD⟩ := h.global
  have h1 : Integrable (fun x : Point 2 => bump (∑ k, x k^2)) :=
    (bump_continuous.comp continuous_sq).integrable_of_hasCompactSupport window_compact
  have h2 : Integrable (fun t : ℝ => t^4 * M) (volume.restrict (Set.Ioc ((2:ℝ)^i) (2^(i+1)))) :=
    (((continuous_pow 4).mul continuous_const).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hr : Measurable fun p : Point 2 × ℝ => ray p.1 p.2 := Measurable.of_eval fun k =>
    (measurable_snd.mul ((measurable_pi_apply k).comp measurable_fst)).floor
  refine (h1.mul_prod h2).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · exact (((measurable_snd.pow_const 4).mul ((measurable_of_countable D).comp hr)).mul
      ((bump_continuous.comp continuous_sq).measurable.comp measurable_fst)).aestronglyMeasurable
  · have h4 : 0 ≤ p.2^4 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h4, abs_of_nonneg (bump_nonneg _),
      mul_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hD _) h4) (bump_nonneg _)

theorem ring_scale (D : Site → ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x : Point 2, t^4 * D (ray x t) * bump (∑ k, x k^2) = t * ring D t := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Point 2))
    (fun y => D (cell y) * bump ((∑ k, y k^2)/t^2)) t (hR := ht.le)
  have h1 : (fun x : Point 2 => t^4 * D (ray x t) * bump (∑ k, x k^2)) =
      fun x => t^4 * (D (cell (t • x)) * bump ((∑ k, (t • x) k^2)/t^2)) := by
    funext x
    have h2 : (∑ k, (t • x) k^2)/t^2 = ∑ k, x k^2 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      field_simp
    rw [h2, mul_assoc]
    rfl
  rw [h1, integral_const_mul, h, Module.finrank_fin_fun, smul_eq_mul, ring]
  field_simp

theorem Decaying.mass_eq (h : Decaying D) (i : ℕ) :
    mass D i = ∫ t in (2:ℝ)^i..2^(i+1), t * ring D t := by
  have hle : (2:ℝ)^i ≤ 2^(i+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 := integral_integral_swap (f := fun (x : Point 2) (t : ℝ) =>
    t^4 * D (ray x t) * bump (∑ k, x k^2)) (h.integrable_prod i)
  rw [intervalIntegral.integral_of_le hle]
  calc mass D i = ∫ x : Point 2, ∫ t in Set.Ioc ((2:ℝ)^i) (2^(i+1)),
        t^4 * D (ray x t) * bump (∑ k, x k^2) := by
        unfold mass layer
        congr 1
        funext x
        rw [integral_mul_const, intervalIntegral.integral_of_le hle]
    _ = _ := h1
    _ = _ := setIntegral_congr_fun measurableSet_Ioc fun t ht =>
        ring_scale D (lt_trans (by positivity) ht.1)

theorem Decaying.ring_integrable (h : Decaying D) (i : ℕ) :
    IntervalIntegrable (fun t => t * ring D t) volume ((2:ℝ)^i) (2^(i+1)) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (pow_le_pow_right₀ (by norm_num) (by omega))]
  refine (h.integrable_prod i).integral_prod_right.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact ring_scale D (lt_trans (by positivity) ht.1)

theorem lattice_integrable (D : Site → ℝ) (i : ℕ) :
    IntervalIntegrable (fun t => t * ∑ x ∈ box (2^(i+2)), D x * bump (square x/t^2)) volume
      ((2:ℝ)^i) (2^(i+1)) := by
  refine ContinuousOn.intervalIntegrable (continuousOn_id.mul (continuousOn_finsetSum _
    fun x _ => continuousOn_const.mul (bump_continuous.comp_continuousOn
      (continuousOn_const.div (continuousOn_id.pow 2) fun t ht => ?_))))
  rw [Set.uIcc_of_le (pow_le_pow_right₀ (by norm_num) (by omega))] at ht
  have : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  positivity

theorem sum_eq_cell (D : Site → ℝ) {i : ℕ} {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2^(i+1)) :
    ∑ x ∈ box (2^(i+2)), D x * bump (square x/t^2) =
      ∫ y, D (cell y) * bump (square (cell y)/t^2) := by
  refine (integral_cell (F := fun x => D x * bump (square x/t^2)) fun z hz => ?_).symm
  rw [mem_box_iff, not_le] at hz
  refine mul_eq_zero_of_right _ (by_contra fun h => ?_)
  have h1 := (bump_support h).2
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : (2:ℝ)^(i+2) < rad z := by exact_mod_cast hz
  rw [pow_succ] at h2
  nlinarith [rad_sq_le_square z]

theorem Decaying.ring_close (h : Decaying D) : ∃ C, 0 ≤ C ∧ ∀ (i : ℕ) (t : ℝ), 2^i ≤ t →
    t ≤ 2^(i+1) → (32:ℝ)^i * |ring D t - ∑ x ∈ box (2^(i+2)), D x * bump (square x/t^2)| ≤
      C * t^2 * energy D (i-2) := by
  obtain ⟨C,hC,hp⟩ := h.point 2
  obtain ⟨L,hL,hc⟩ := bump_cell
  obtain ⟨M,hM,hD⟩ := h.global
  obtain ⟨B,hB⟩ := bump_continuous.bounded_above_of_compact_support
    (HasCompactSupport.intro (isCompact_Icc (a := 1) (b := 4))
      fun s hs => by_contra fun h => hs (bump_support h))
  refine ⟨216*(C*L), by positivity, fun i t ht ht2 => ?_⟩
  have h1 : 1 ≤ t := (one_le_pow₀ (by norm_num)).trans ht
  have ht0 : 0 < t := one_pos.trans_le h1
  have hE := (h.regular.pos (i-2)).le
  have h32 : (0:ℝ) < 32^i := by positivity
  have hi (f : Point 2 → ℝ) (hf : Measurable f)
      (h0 : ∀ y : Point 2, 3*t < ‖y‖ → bump (f y) = 0) :
      Integrable fun y => D (cell y) * bump (f y) := by
    refine integrable_ball (M := M * B) (R := 3*t) (((measurable_of_countable D).comp
      measurable_cell).mul (bump_continuous.measurable.comp hf)) (fun y => ?_) fun y hy => ?_
    · rw [abs_mul]
      exact mul_le_mul (hD _) (hB _) (abs_nonneg _) hM
    · rw [mem_closedBall_zero_iff, not_le] at hy
      rw [h0 y hy, mul_zero]
  rw [sum_eq_cell D ht0 ht2, ring, ← integral_sub
    (hi _ (continuous_sq.measurable.div_const _) fun y hy => (bump_far h1 hy).1)
    (hi (fun y => square (cell y)/t^2) (((measurable_of_countable square).comp measurable_cell).div_const _)
      fun y hy => (bump_far h1 hy).2)]
  have h2 := abs_integral_ball (R := 3*t) (M := C * energy D (i-2) / 32^i * (L/t))
    (f := fun y => D (cell y) * bump ((∑ k, y k^2)/t^2) -
      D (cell y) * bump (square (cell y)/t^2)) (by positivity) (fun y hy => ?_) fun y hy => ?_
  · calc _ ≤ 32^i * (C * energy D (i-2) / 32^i * (L/t) * (2*(3*t))^3) := by gcongr
      _ = _ := by field_simp; ring
  · rw [mem_closedBall_zero_iff] at hy
    rw [← mul_sub, abs_mul]
    by_cases h0 : bump ((∑ k, y k^2)/t^2) ≠ 0 ∨ bump (square (cell y)/t^2) ≠ 0
    · refine mul_le_mul ?_ (hc t y h1 hy) (abs_nonneg _) (by positivity)
      rw [le_div_iff₀ h32, mul_comm]
      refine hp i (cell y) fun hi => ?_
      have h4 : (4:ℝ) ≤ t := le_trans (by
        calc (4:ℝ) = 2^2 := by norm_num
          _ ≤ 2^i := pow_le_pow_right₀ (by norm_num) (by omega)) ht
      have := ht.trans (rad_cell_lower h4 h0)
      exact_mod_cast this
    · push Not at h0
      rw [h0.1, h0.2, sub_self, abs_zero, mul_zero]
      positivity
  · rw [mem_closedBall_zero_iff, not_le] at hy
    rw [(bump_far h1 hy).1, (bump_far h1 hy).2, sub_self]

/-- The lattice increment and the window integral agree up to one scale. -/
theorem Decaying.mass_close (h : Decaying D) : ∃ C, 0 ≤ C ∧ ∀ i,
    |lattice D i - mass D i| ≤ C * ((2:ℝ)^i)⁻¹ * energy D (i-2) := by
  obtain ⟨C,hC,hc⟩ := h.ring_close
  refine ⟨8*C, by positivity, fun i => ?_⟩
  have h2 : (0:ℝ) < 2^i := by positivity
  have hE := (h.regular.pos (i-2)).le
  rw [h.mass_eq, lattice, abs_sub_comm, ← intervalIntegral.integral_sub (h.ring_integrable i)
    (lattice_integrable D i)]
  have h32 : (32:ℝ)^i = (2^i)^5 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (2:ℝ)^i) (b := 2^(i+1))
    (f := fun t => t * ring D t - t * ∑ x ∈ box (2^(i+2)), D x * bump (square x/t^2))
    (C := (2^i*2) * (C * (2^i*2)^2 * energy D (i-2) / 32^i)) fun t ht => ?_).trans (le_of_eq ?_)
  · rw [Set.uIoc_of_le (pow_le_pow_right₀ (by norm_num) (by omega))] at ht
    have ht0 := h2.trans ht.1
    have ht2 := ht.2
    rw [pow_succ] at ht2
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos ht0]
    refine mul_le_mul ht2 ?_ (abs_nonneg _) (by positivity)
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine (hc i t ht.1.le ht.2).trans ?_
    gcongr
  · have h4 : (2:ℝ)^(i+1) - 2^i = 2^i := by rw [pow_succ]; ring
    rw [h4, abs_of_pos h2, h32]
    field_simp
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
