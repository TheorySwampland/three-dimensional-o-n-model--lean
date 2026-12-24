module

public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Series
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! A lattice kernel with an integrable symbol, summed against two absolutely
summable weights, is the integral of the symbol over the unit cell against the
two trigonometric series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude

open MeasureTheory Set
open scoped ComplexConjugate Pointwise

theorem smul_cell : (2 * Real.pi) • cell = zone := by
  have hp : 0 < 2 * Real.pi := by positivity
  ext k
  rw [mem_smul_set_iff_inv_smul_mem₀ hp.ne']
  simp only [cell, zone, mem_Icc, Pi.le_def, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div,
    le_div_iff₀ hp, div_le_iff₀ hp]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_) <;>
    constructor <;> intro h <;> linarith

theorem measurableSet_cell : MeasurableSet cell := measurableSet_Icc

variable {K : Site → ℝ} {F : Momentum → ℂ}

theorem integrableOn_scaled (h : IntegrableOn F zone) :
    IntegrableOn (fun t => F ((2 * Real.pi) • t)) cell := by
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  rw [← integrable_indicator_iff measurableSet_cell]
  have hz : Integrable (zone.indicator F) := (integrable_indicator_iff measurableSet_Icc).mpr h
  have hi := Integrable.comp_smul hz hp
  refine hi.congr (.of_forall fun t => ?_)
  have hm : (2 * Real.pi) • t ∈ zone ↔ t ∈ cell := by
    rw [← smul_cell, smul_mem_smul_set_iff₀ hp]
  let H (t : Momentum) := F ((2 * Real.pi) • t)
  by_cases ht : t ∈ cell
  · exact (indicator_of_mem (hm.mpr ht) F).trans (indicator_of_mem ht H).symm
  · exact (indicator_of_notMem (mt hm.mp ht) F).trans (indicator_of_notMem ht H).symm

/-- The inversion formula in units of full turns. -/
theorem kernel_eq (h : HasSymbol K 0 F) (x : Site) :
    (K x : ℂ) = ∫ t in cell, turn x t * F ((2 * Real.pi) • t) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have he := Measure.setIntegral_comp_smul_of_pos  volume (fun k : Momentum =>
    Complex.exp (Complex.I * (∑ i, k i * ((x i : ℝ) + (0 : Momentum) i) : ℝ)) * F k) cell hp
  rw [smul_cell] at he
  rw [h.2.2 x, div_eq_inv_mul]
  refine Eq.trans ?_ (he.symm.trans ?_)
  · rw [Module.finrank_fin_fun, Complex.real_smul]
    push_cast
    rfl
  · refine setIntegral_congr_fun measurableSet_cell fun t _ => ?_
    refine congrArg (· * F ((2 * Real.pi) • t)) (congrArg Complex.exp ?_)
    push_cast
    simp only [Finset.mul_sum, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring

theorem turn_sub (x y : Site) (t : Momentum) : turn (y - x) t = conj (turn x t) * turn y t := by
  simp only [turn, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, Pi.sub_apply, Int.cast_sub,
    sub_mul, Finset.sum_sub_distrib]
  push_cast
  ring

theorem hasSum_kernel (h : HasSymbol K 0 F) {a b : Site → ℂ} {A B : Momentum → ℂ}
    (ha : Summable fun x => ‖a x‖) (hb : Summable fun x => ‖b x‖)
    (hA : ∀ t ∈ cell, HasSum (fun x => a x * turn x t) (A t))
    (hB : ∀ t ∈ cell, HasSum (fun x => b x * turn x t) (B t)) :
    HasSum (fun q : Site × Site => conj (a q.1) * b q.2 * (K (q.2 - q.1) : ℂ))
      (∫ t in cell, conj (A t) * B t * F ((2 * Real.pi) • t)) := by
  let H (t : Momentum) := F ((2 * Real.pi) • t)
  have hH : IntegrableOn H cell := integrableOn_scaled h.1
  let T (q : Site × Site) (t : Momentum) : ℂ :=
    (conj (a q.1 * turn q.1 t) * (b q.2 * turn q.2 t)) * H t
  have hn (q : Site × Site) (t : Momentum) : ‖T q t‖ = ‖a q.1‖ * ‖b q.2‖ * ‖H t‖ := by
    simp only [T, norm_mul, Complex.norm_conj, norm_turn, mul_one]
  have hc (q : Site × Site) : Continuous fun t =>
      conj (a q.1 * turn q.1 t) * (b q.2 * turn q.2 t) :=
    (Complex.continuous_conj.comp (continuous_const.mul (continuous_turn _))).mul
      (continuous_const.mul (continuous_turn _))
  have hi (q : Site × Site) : Integrable (T q) (volume.restrict cell) := by
    refine (hH.norm.const_mul (‖a q.1‖ * ‖b q.2‖)).mono'
      ((hc q).aestronglyMeasurable.mul hH.aestronglyMeasurable) (.of_forall fun t => (hn q t).le)
  have hs : Summable fun q : Site × Site => ‖a q.1‖ * ‖b q.2‖ :=
    ha.mul_of_nonneg hb (fun _ => norm_nonneg _) fun _ => norm_nonneg _
  have hsum := hasSum_integral_of_summable_integral_norm hi (by
    simp only [hn, integral_const_mul]
    exact hs.mul_right _)
  have he (q : Site × Site) : (∫ t in cell, T q t) =
      conj (a q.1) * b q.2 * (K (q.2 - q.1) : ℂ) := by
    rw [kernel_eq h, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [T, H, turn_sub, map_mul]
    ring
  have hv : (∫ t in cell, ∑' q, T q t) = ∫ t in cell, conj (A t) * B t * H t := by
    refine setIntegral_congr_fun measurableSet_cell fun t ht => ?_
    have hna : Summable fun x => ‖conj (a x * turn x t)‖ := by
      simpa only [Complex.norm_conj, norm_mul, norm_turn, mul_one] using ha
    have hnb : Summable fun x => ‖b x * turn x t‖ := by
      simpa only [norm_mul, norm_turn, mul_one] using hb
    have hc := (hA t ht).map (starRingEnd ℂ) Complex.continuous_conj
    exact ((hc.mul (hB t ht) (summable_mul_of_summable_norm hna hnb)).mul_right (H t)).tsum_eq
  simp only [he, hv] at hsum
  exact hsum

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude
end
