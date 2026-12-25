module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity.Window
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Project
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Size
import Mathlib.Tactic

/-! The mean square of a sampled window is its Newton energy in the units of the radius,
steep/capacity.md, the inner product. The window left over at a large radius has a small
energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity

open Filter MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space laplacian continuous_laplacian)
open Tensor (point family_sum)
open Chain (sample potential sample_support sample_sum far)
open Duration (Window window)
open Ratio (against continuous_window)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {f : Space → ℝ} {L : ℕ}

/-- The mean square of a window by its potential. -/
theorem square_window (h : Threshold.BoundaryState β ν) (w : Window) :
    square ν (window i j w) = w.sum fun y r => r * potential i j ν w y := by
  have h1 : square ν (window i j w) = Duration.two i j ν w w := by
    rw [Duration.two, Duration.windowed_re, square]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [Duration.spread, Multiset.map_singleton, Multiset.prod_singleton]
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h1, Ratio.two_sum h.stationary, Finset.sum_comm, Finsupp.sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [potential, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Cauchy's inequality for a reading and a window. -/
theorem abs_against_le {U : SpinConfiguration N → ℂ} (hU : Continuous U) (w : Window) :
    |against i j ν U w| ≤ √(square ν U) * √(square ν (window i j w)) := by
  have h1 : MemLp U 2 ν.toMeasure := hU.memLp_of_hasCompactSupport (.of_compactSpace _)
  have h2 : MemLp (window i j w) 2 ν.toMeasure :=
    (continuous_window i j w).memLp_of_hasCompactSupport (.of_compactSpace _)
  have h3 : against i j ν U w = (inner ℂ (h2.toLp _) (h1.toLp _)).re := by
    rw [re_inner_toLp h2 h1, against]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have h4 (F : SpinConfiguration N → ℂ) (hF : MemLp F 2 ν.toMeasure) :
      √(square ν F) = ‖hF.toLp F‖ := by
    rw [square, ← norm_sq_toLp hF, Real.sqrt_sq (norm_nonneg _)]
  rw [h3, h4 U h1, h4 _ h2, mul_comm]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

section Limit

variable (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hq : Combine.Quadratic ν)
include hN h hij hq

/-- The mean square of a window is the Riemann sum of its energy. -/
theorem square_limit (hf : Continuous f) (hL : 1 ≤ L) (hs : tsupport f ⊆ Metric.ball 0 L) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ R : ℕ in atTop, |square ν (window i j (sample R L f)) -
      axial i j ν R * ((∑ y ∈ box (L * R), f (point R y) *
        ∫ x, f x * ‖x - point R y‖⁻¹) / (R:ℝ) ^ 3)| ≤ η * axial i j ν R := by
  obtain ⟨K, hK0, hK⟩ := exists_sup hf hs
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  let η' := η / (27 * L ^ 3 * K)
  have hη' : 0 < η' := by positivity
  filter_upwards [potential_limit hN h hij hq hf hL (zero_of_ball hs)
    (isCompact_closedBall (0 : Space) L) hη', eventually_ge_atTop 1] with R h1 hR
  have hg := (Growth.profile h hij).pos R
  have hr : (0:ℝ) < (R:ℝ) ^ 3 := by have : (0:ℝ) < R := by exact_mod_cast hR
                                    positivity
  have h2 := sample_weight hK hL hR
  rw [sample_sum _ fun _ => abs_zero] at h2
  rw [square_window h, sample_sum (fun y r => r * potential i j ν (sample R L f) y) fun _ => zero_mul _,
    Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h3 (y : Site) : |f (point R y) / (R:ℝ) ^ 3 * potential i j ν (sample R L f) y -
      axial i j ν R * (f (point R y) * (∫ x, f x * ‖x - point R y‖⁻¹) / (R:ℝ) ^ 3)| ≤
        |f (point R y) / (R:ℝ) ^ 3| * (η' * axial i j ν R) := by
    have e1 : f (point R y) / (R:ℝ) ^ 3 * potential i j ν (sample R L f) y -
        axial i j ν R * (f (point R y) * (∫ x, f x * ‖x - point R y‖⁻¹) / (R:ℝ) ^ 3) =
          f (point R y) / (R:ℝ) ^ 3 * (potential i j ν (sample R L f) y -
            axial i j ν R * ∫ x, f x * ‖x - point R y‖⁻¹) := by ring
    rw [e1, abs_mul]
    by_cases h0 : f (point R y) = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (h1 y (mem_closedBall_zero_iff.mpr
        (not_lt.mp fun h => h0 (zero_of_ball hs _ h.le)))) (abs_nonneg _)
  refine (Finset.sum_le_sum fun y _ => h3 y).trans ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
  simp only [η']
  field_simp

/-- The mean square of a window with a continuous potential. -/
theorem square_le_energy {I : Space → ℝ} (hf : Continuous f) (hI : Continuous I) (hL : 1 ≤ L)
    (hs : tsupport f ⊆ Metric.ball 0 L) (hfI : ∀ y, ∫ x, f x * ‖x - y‖⁻¹ = I y) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ R : ℕ in atTop, square ν (window i j (sample R L f)) ≤
      axial i j ν R * ((∫ x, f x * I x) + η) := by
  have hsz := zero_of_ball hs
  have hfc : Continuous fun x => f x * I x := hf.mul hI
  have hcs : HasCompactSupport fun x => f x * I x := .of_support_subset_isCompact
    (isCompact_closedBall (0 : Space) L) fun x hx => mem_closedBall_zero_iff.mpr
      (not_lt.mp fun h => hx (by simp only [hsz x h.le, zero_mul]))
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hfc
  filter_upwards [square_limit hN h hij hq hf hL hs (half_pos hη),
    family_sum (F := fun _ x => f x * I x) (M := M) (L := L) (hfc.comp continuous_snd)
      (fun _ x => hM x) (fun _ x hx => by rw [hsz x hx, zero_mul]) (isCompact_singleton (x := (0:Space)))
      (I := fun _ => ∫ x, f x * I x) continuous_const (fun _ _ => rfl) (half_pos hη),
    eventually_ge_atTop 1] with R h1 h2 hR
  have hg := (Growth.profile h hij).pos R
  have hr : (0:ℝ) < (R:ℝ) ^ 3 := by have : (0:ℝ) < R := by exact_mod_cast hR
                                    positivity
  simp only [hfI] at h1
  have h3 := (abs_le.mp (h2 0 rfl)).2
  have h4 : (∑ y ∈ box (L * R), f (point R y) * I (point R y)) / (R:ℝ) ^ 3 ≤
      (∫ x, f x * I x) + η / 2 := by
    rw [div_le_iff₀ hr]
    linarith
  have h5 := (abs_le.mp h1).2
  have h6 := mul_le_mul_of_nonneg_left h4 hg.le
  linarith

/-- The mean square of a window with a small potential. -/
theorem square_le_small {K P : ℝ} (hf : Continuous f) (hL : 1 ≤ L)
    (hs : tsupport f ⊆ Metric.ball 0 L) (hK : ∀ x, |f x| ≤ K)
    (hP : ∀ y ∈ Metric.closedBall (0 : Space) L, |∫ x, f x * ‖x - y‖⁻¹| ≤ P) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ R : ℕ in atTop, square ν (window i j (sample R L f)) ≤
      axial i j ν R * (27 * L ^ 3 * K * P + η) := by
  filter_upwards [square_limit hN h hij hq hf hL hs hη, eventually_ge_atTop 1] with R h1 hR
  have hg := (Growth.profile h hij).pos R
  have h2 := sample_weight hK hL hR
  rw [sample_sum _ fun _ => abs_zero] at h2
  have hP0 : 0 ≤ P := (abs_nonneg _).trans (hP 0 (by simp))
  have h3 : (∑ y ∈ box (L * R), f (point R y) * ∫ x, f x * ‖x - point R y‖⁻¹) / (R:ℝ) ^ 3 ≤
      27 * L ^ 3 * K * P := by
    rw [Finset.sum_div]
    refine le_trans (Finset.sum_le_sum fun y _ => ?_)
      ((Finset.sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right h2 hP0))
    have e1 : f (point R y) * (∫ x, f x * ‖x - point R y‖⁻¹) / (R:ℝ) ^ 3 =
        f (point R y) / (R:ℝ) ^ 3 * ∫ x, f x * ‖x - point R y‖⁻¹ := by ring
    rw [e1]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    by_cases h0 : f (point R y) = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (hP _ (mem_closedBall_zero_iff.mpr
        (not_lt.mp fun h => h0 (zero_of_ball hs _ h.le)))) (abs_nonneg _)
  have h5 := (abs_le.mp h1).2
  have h6 := mul_le_mul_of_nonneg_left h3 hg.le
  linarith

end Limit

/-- The potential of a bounded window in a ball. -/
theorem abs_potential_le {K r : ℝ} (hr : 0 < r) (hs : ∀ x, r ≤ ‖x‖ → f x = 0)
    (hK : ∀ x, |f x| ≤ K) {y : Space} (hy : ‖y‖ ≤ r) :
    |∫ x, f x * ‖x - y‖⁻¹| ≤ K * (2 * Real.pi * (2 * r) ^ 2) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  let J (x : Space) : ℝ := (Metric.ball (0 : Space) (2 * r)).indicator (fun x => ‖x‖⁻¹) (x - y)
  have hJ : Integrable J := ((integrable_indicator_iff measurableSet_ball).mpr
    (integrable_ball_inv (2 * r))).comp_sub_right y
  have hJ2 : ∫ x, J x = 2 * Real.pi * (2 * r) ^ 2 := by
    rw [← integral_ball_inv (by positivity : 0 < 2 * r), ← integral_indicator measurableSet_ball]
    exact integral_sub_right_eq_self
      (fun x => (Metric.ball (0 : Space) (2 * r)).indicator (fun x => ‖x‖⁻¹) x) y
  rw [← hJ2, ← integral_const_mul]
  suffices hd : ∀ x, ‖f x * ‖x - y‖⁻¹‖ ≤ K * J x from
    norm_integral_le_of_norm_le (hJ.const_mul K) (ae_of_all _ hd)
  intro x
  rw [norm_mul, Real.norm_eq_abs, norm_inv, norm_norm]
  by_cases h0 : ‖x‖ < r
  · have h1 : J x = ‖x - y‖⁻¹ := indicator_of_mem (mem_ball_zero_iff.mpr
      ((norm_sub_le x y).trans_lt (by linarith))) _
    rw [h1]
    exact mul_le_mul_of_nonneg_right (hK x) (inv_nonneg.mpr (norm_nonneg _))
  · rw [hs x (not_lt.mp h0), abs_zero, zero_mul]
    exact mul_nonneg hK0 (indicator_nonneg (fun x _ => inv_nonneg.mpr (norm_nonneg x)) _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity
end
